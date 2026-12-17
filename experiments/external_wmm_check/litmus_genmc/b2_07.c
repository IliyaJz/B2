#include <pthread.h>
#include <stdatomic.h>
#include <assert.h>
atomic_int marker, phase;
int before;
int bad;
atomic_int root0 = 0;
atomic_int D0 = 1;
int pay = 0;
void *t0(void *arg) {
    pay = 10;
    atomic_store_explicit(&root0, 1, memory_order_seq_cst);
    return 0;
}
void *t1(void *arg) {
    int expected_C_cas0 = 1;
    if (!atomic_compare_exchange_strong_explicit(&root0, &expected_C_cas0, 2, memory_order_seq_cst, memory_order_seq_cst)) return 0;
    atomic_store_explicit(&D0, 2, memory_order_seq_cst);
    return 0;
}
void *t2(void *arg) {
    int expected_B_claim = 2;
    if (!atomic_compare_exchange_strong_explicit(&D0, &expected_B_claim, 3, memory_order_seq_cst, memory_order_seq_cst)) return 0;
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
