#define B2_NO_OP_CLOCK
#include "b2_q1_experiments.cpp"
#include <barrier>
#include <sched.h>
#include <memory>
#include <unistd.h>
using namespace bench;
using namespace b2;
struct Case { unsigned P,R,T,d,L,reads,stall,reps,ops,stop=999; };
struct alignas(64) Counts { uint64_t retries=0, visits=0, probes=0; };
long rss(){
  std::ifstream stat("/proc/self/statm");
  long total, resident;
  stat>>total>>resident;
  return resident*sysconf(_SC_PAGESIZE);
}
void run(Case c) {
  auto [P,R,T,d,L,pct,stall,reps,n,stop]=c;
  unsigned f=stop==999?P-1:stop;
  std::vector<std::string> names={"Retention","Separate","Combined","Mutex","Seqlock","HP"};
  if(d || stall || sizeof(Comparison)==4)names.resize(3);
  for(unsigned seed=0;seed<=reps;seed++){
    std::vector<std::vector<unsigned>> stream(P,std::vector<unsigned>(n));
    std::vector<uint64_t> expected(R,1);
    for(unsigned t=0;t<P;t++){
      std::mt19937 gen(seed*12345+t);
      for(auto& x:stream[t]){
        x=gen()%R;
        if(gen()%100<pct)x+=R;
        else expected[x]++;
      }
    }
    for(unsigned pos=0;pos<names.size();pos++){
      unsigned k=(seed+pos)%names.size();
      Config cfg{Variant(k<3?k:0),R,f,T,k?d:P,P,L};
      std::unique_ptr<B2Runtime> b;
      std::unique_ptr<MutexBaseline> m;
      std::unique_ptr<SeqlockBaseline> s;
      std::unique_ptr<HazardPtrBaseline> h;
      size_t model=0, slots=0, elements=0;
      if(k<3){
        b=std::make_unique<B2Runtime>(cfg);
        slots=b->M();
        elements=slots*L+R*sizeof(Comparison)+8*(b->S()+6*P);
        model=elements-(k==0?32*P:0);
      } else if(k==3){
        m=std::make_unique<MutexBaseline>(R,L);
        model=elements=m->shared_bytes();slots=R;
      } else if(k==4){
        s=std::make_unique<SeqlockBaseline>(R,L);
        model=elements=s->shared_bytes();slots=R;
      } else {
        h=std::make_unique<HazardPtrBaseline>(R,P,L);
        model=elements=h->shared_bytes();slots=h->slots();
      }
      std::vector<Counts> stats(P);
      std::vector<std::thread> threads;
      Clock::time_point start,finish;
      long resident=0;
      std::barrier ready(P,[&]() noexcept{resident=rss();start=Clock::now();});
      std::barrier done(P,[&]() noexcept{finish=Clock::now();});
      for(unsigned t=0;t<P;t++)threads.emplace_back([&,t]{
        cpu_set_t set;CPU_ZERO(&set);CPU_SET((t%6)*2+t/6,&set);
        if(sched_setaffinity(0,sizeof(set),&set))std::abort();
        std::vector<uint64_t> in(L/8),out(L/8),a(P),help(P);
        unsigned cursor=t;
        uint64_t seq;
        ready.arrive_and_wait();
        for(unsigned i=0;i<n;i++){
          unsigned x=stream[t][i], q=x%R;
          bool ok;
          if(x>=R)ok=b?b->read_root(t,q,in,seq):m?m->read_root(q,in,seq):s?s->read_root(q,in,seq):h->read_root(t,q,in,seq);
          else if(b){
            auto z=b->transform_root(t,q,t<d,(!t && i%100==0)?stall:0,t+i,in,out,a,help);
            stats[t].retries+=z.retries;stats[t].visits+=z.visits;stats[t].probes+=z.dir_sc_probes;
            ok=!z.torn_read;
          }else ok=m?m->transform_root(t,q,in,out):s?s->transform_root(t,q,in,out):h->transform_root(t,q,cursor,in,out);
          if(!ok)std::abort();
        }
        done.arrive_and_wait();
      });
      for(auto& th:threads)th.join();
      std::vector<uint64_t> in;
      uint64_t seq;
      for(unsigned q=0;q<R;q++){
        bool ok=b?b->read_root(0,q,in,seq):m?m->read_root(q,in,seq):s?s->read_root(q,in,seq):h->read_root(0,q,in,seq);
        if(!ok || seq!=expected[q]) std::abort();
      }
      if((b&&!b->verify_slot_conservation())||(h&&!h->clean()))std::abort();
      Counts z;
      for(auto a:stats){z.retries+=a.retries;z.probes+=a.probes;z.visits+=a.visits;}
      std::cout<<sizeof(Comparison)*8<<','<<P<<','<<R<<','<<f<<','<<T<<','<<d<<','<<L<<','<<pct<<','<<stall<<','<<seed<<','<<pos<<','<<names[k]<<','<<slots<<','<<model<<','<<elements<<','<<resident<<','<<P*(2*L+16*P)<<','<<n*P<<','<<std::accumulate(expected.begin(),expected.end(),uint64_t(0))-R<<','<<std::setprecision(12)<<std::chrono::duration<double>(finish-start).count()<<',';
      if(b)std::cout<<z.retries<<','<<z.probes<<','<<z.visits;
      else std::cout<<",,";
      std::cout<<",1"<<std::endl;
    }
  }
}
int main(){
  std::cout<<"width,P,R,f,T,d_case,L,read_pct,stall_us,seed,pos,policy,slots,model,shared_elements,rss_ready,scratch,ops,writes,seconds,retries,probes,visits,ok\n";
  if(sizeof(Comparison)==4){
    for(unsigned L:{4096,65536,1048576})run({5,2,4,0,L,0,0,18,134217728/L});
    return 0;
  }
  for(unsigned L:{64,256,4096,65536,1048576})
    run({5,2,1,0,L,0,0,18,std::min(75000u,134217728/L)});
  run({4,2,2,0,256,0,0,18,75000,2});
  for(unsigned p:{3,8})run({p,2,2,0,256,0,0,6,30000,2});
  for(unsigned T:{4,65536})run({5,2,T,0,256,0,0,6,30000});
  for(unsigned p:{1,4,12})run({p,2,1,0,256,0,0,6,30000});
  for(unsigned pct:{50,95})run({5,2,1,0,256,pct,0,6,50000});
  run({5,64,1,0,256,0,0,6,30000});
  run({5,2,1,2,256,0,0,6,30000});
  run({5,2,1,0,256,0,100,6,10000});
}
