// Suspend at the actual OFFER store before STAGED -> ARMED.
#define B2_SCHEDULE
#include "b2_protocol.hpp"
#include <condition_variable>
#include <mutex>
#include <iostream>
using namespace b2;
std::mutex mu;
std::condition_variable cv;
unsigned posts;
bool release_all,pause_test;
void b2::on_post(unsigned t){
  std::unique_lock lock(mu);
  if(release_all || (pause_test && t))return;
  unsigned mine=++posts;
  cv.notify_all();
  if(!pause_test && mine>=1000)release_all=true;
  cv.wait(lock,[=]{return release_all || (!pause_test && posts>mine);});
}

void run(Variant policy,bool pause){
  posts=0;release_all=false;pause_test=pause;
  B2Runtime pool({policy,1,1,1,0,2,64});
  uint64_t retries[2]={};
  auto writer=[&](unsigned t,unsigned n){
    std::vector<uint64_t> x,y,a,h;
    for(unsigned i=0;i<n;i++){
      auto z=pool.transform_root(t,0,false,0,t+i,x,y,a,h);
      assert(!z.torn_read);
      retries[t]+=z.retries;
    }
  };
  std::thread first(writer,0,1);
  {std::unique_lock lock(mu);cv.wait(lock,[]{return posts==1;});}
  unsigned n=pause?10000:1;
  if(pause){
    writer(1,n);
    std::vector<uint64_t> x;uint64_t seq;
    assert(pool.read_root(1,0,x,seq)&&seq==n+1);
    std::lock_guard lock(mu);release_all=true;cv.notify_all();
  }else{
    std::thread second(writer,1,n);
    // For passive visits the first writer commits. The second retries
    // after its stale comparison and must be released when the first exits.
    first.join();
    {std::lock_guard lock(mu);release_all=true;cv.notify_all();}
    second.join();
  }
  if(first.joinable())first.join();
  uint64_t seq;std::vector<uint64_t> x;
  assert(pool.read_root(1,0,x,seq)&&seq==n+2&&pool.verify_slot_conservation());
  std::cout<<variant_name(policy)<<" paused="<<pause<<" posts_before_release="<<posts
           <<" retries="<<retries[0]+retries[1]<<" final="<<seq<<std::endl;
#ifdef B2_EAGER_NEGATIVE_CONTROL
  assert(pause||posts==1000);
#else
  assert(pause||posts==2);
#endif
}
int main(){
  for(auto v:{Variant::CompactOffer,Variant::CombinedAppendixA}){
    run(v,false);run(v,true);
  }
}
