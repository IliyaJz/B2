#include <pthread.h>
#include <stdatomic.h>
#include <assert.h>
atomic_int marker, phase;
int before;
int bad;
atomic_int D1 = 0;
atomic_int root = 0;
void *t0(void *arg) {
    atomic_store_explicit(&D1, 1, memory_order_seq_cst);
    atomic_store_explicit(&root, 1, memory_order_seq_cst);
    atomic_store(&marker, 1);
    atomic_store_explicit(&D1, 2, memory_order_seq_cst);
    return 0;
}
void *t1(void *arg) {
    int B_val = atomic_load_explicit(&root, memory_order_seq_cst);
    int B_hint1 = atomic_load_explicit(&D1, memory_order_relaxed);
    atomic_thread_fence(memory_order_seq_cst);
    int expected_B_disp = 1;
    if (!atomic_compare_exchange_strong_explicit(&root, &expected_B_disp, 2, memory_order_seq_cst, memory_order_seq_cst)) return 0;
    assert(B_val != 1 || B_hint1 != 2 || atomic_load(&marker));
    return 0;
}
int main(void) {
    pthread_t threads[2];
    pthread_create(&threads[0], 0, t0, 0);
    pthread_create(&threads[1], 0, t1, 0);
    pthread_join(threads[0], 0);
    pthread_join(threads[1], 0);
    return 0;
}
