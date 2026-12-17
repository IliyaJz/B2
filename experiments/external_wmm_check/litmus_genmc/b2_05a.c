#include <pthread.h>
#include <stdatomic.h>
#include <assert.h>
atomic_int marker, phase;
int before;
int bad;
atomic_int D0 = 0;
atomic_int root = 0;
void *t0(void *arg) {
    atomic_store_explicit(&D0, 1, memory_order_seq_cst);
    atomic_store_explicit(&root, 2, memory_order_seq_cst);
    atomic_store_explicit(&D0, 3, memory_order_seq_cst);
    before = !atomic_load(&marker);
    return 0;
}
void *t1(void *arg) {
    int B_val1 = atomic_load_explicit(&root, memory_order_seq_cst);
    int B_filt1 = atomic_load_explicit(&D0, memory_order_relaxed);
    int B_probe1 = atomic_load_explicit(&D0, memory_order_relaxed);
    atomic_store(&marker, 1);
    int B_val2 = atomic_load_explicit(&root, memory_order_seq_cst);
    int B_filt2 = atomic_load_explicit(&D0, memory_order_relaxed);
    int B_probe2 = atomic_load_explicit(&D0, memory_order_relaxed);
    bad = B_val1==2 && B_val2==2 && B_filt1==1 && B_probe1==1 && B_filt2==1 && B_probe2==1;
    return 0;
}
int main(void) {
    pthread_t threads[2];
    pthread_create(&threads[0], 0, t0, 0);
    pthread_create(&threads[1], 0, t1, 0);
    pthread_join(threads[0], 0);
    pthread_join(threads[1], 0);
    assert(!(before && bad));
    return 0;
}
