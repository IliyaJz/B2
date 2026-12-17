#include <pthread.h>
#include <stdatomic.h>
#include <assert.h>
atomic_int marker, phase;
int before;
int bad;
atomic_int D0 = 0;
void *t0(void *arg) {
    atomic_store_explicit(&D0, 1, memory_order_seq_cst);
    if (!atomic_load(&marker)) return 0;
    int expected_I_settle = 1;
    if (!atomic_compare_exchange_strong_explicit(&D0, &expected_I_settle, 0, memory_order_seq_cst, memory_order_seq_cst)) return 0;
    atomic_store_explicit(&D0, 1, memory_order_seq_cst);
    atomic_store(&phase, 1);
    return 0;
}
void *t1(void *arg) {
    int H_read = atomic_load_explicit(&D0, memory_order_seq_cst);
    if (H_read != 1) return 0;
    atomic_store(&marker, 1);
    if (!atomic_load(&phase)) return 0;
    int expected_H_cas = 1;
    if (!atomic_compare_exchange_strong_explicit(&D0, &expected_H_cas, 9, memory_order_seq_cst, memory_order_seq_cst)) return 0;
    assert(0); // successful CAS with obsolete label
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
