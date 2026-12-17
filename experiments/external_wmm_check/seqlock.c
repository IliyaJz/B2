// One acquisition attempt per writer. No wrap in this model.
#include <pthread.h>
#include <stdatomic.h>
#include <assert.h>
atomic_uint count, a, b;

void *writer(void *arg) {
    unsigned v = atomic_load_explicit(&count, memory_order_relaxed);
    if ((v & 1) || !atomic_compare_exchange_strong_explicit(&count, &v, v + 1,
            memory_order_acquire, memory_order_relaxed)) return 0;
#ifndef NO_RELEASE
    atomic_thread_fence(memory_order_release);
#endif
    atomic_store_explicit(&a, v + 2, memory_order_relaxed);
    atomic_store_explicit(&b, v + 2, memory_order_relaxed);
    atomic_store_explicit(&count, v + 2, memory_order_release);
    return 0;
}
void *reader(void *arg) {
    unsigned v = atomic_load_explicit(&count, memory_order_acquire);
    if (v & 1) return 0;
    unsigned x = atomic_load_explicit(&a, memory_order_relaxed);
    unsigned y = atomic_load_explicit(&b, memory_order_relaxed);
#ifndef NO_ACQUIRE
    atomic_thread_fence(memory_order_acquire);
#endif
    if (v == atomic_load_explicit(&count, memory_order_relaxed))
        assert(x == v && y == v);
    return 0;
}
int main(void) {
    pthread_t w1, w2, r;
    pthread_create(&w1, 0, writer, 0);
    pthread_create(&w2, 0, writer, 0);
    pthread_create(&r, 0, reader, 0);
    pthread_join(w1, 0);
    pthread_join(w2, 0);
    pthread_join(r, 0);
    assert(count == a && count == b && (count == 2 || count == 4));
    return 0;
}
