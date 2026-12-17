#include <pthread.h>
#include <stdatomic.h>
#include <assert.h>
atomic_int marker, phase;
int before;
int bad;
atomic_int A0 = 0;
int pay = 10;
void *t0(void *arg) {
    volatile int copy = pay;
    atomic_store_explicit(&A0, 1, memory_order_seq_cst);
    return 0;
}
void *t1(void *arg) {
    int expected_C_rmw = 1;
    if (!atomic_compare_exchange_strong_explicit(&A0, &expected_C_rmw, 2, memory_order_seq_cst, memory_order_seq_cst)) return 0;
    return 0;
}
void *t2(void *arg) {
    atomic_thread_fence(memory_order_seq_cst);
    if (atomic_load_explicit(&A0, memory_order_relaxed) != 2) return 0;
    atomic_thread_fence(memory_order_seq_cst);
    pay = 20;
    return 0;
}
int main(void) {
    pthread_t threads[3];
    pthread_create(&threads[0], 0, t0, 0);
    pthread_create(&threads[1], 0, t1, 0);
    pthread_create(&threads[2], 0, t2, 0);
    pthread_join(threads[0], 0);
    pthread_join(threads[1], 0);
    pthread_join(threads[2], 0);
    return 0;
}
