/* Slice beginning after an offer has been posted for slot 2, from source 0.
 * A competing writer may displace source 0 with slot 1 and claim slot 0.
 * A helper may settle the first offer. No reuse or announcement clearing.
 * root==0 is possible again only after the successful cancellation.
 */
#include <stdatomic.h>
#include <assert.h>
#include <pthread.h>
enum { STAGED, ARMED, CANCELED };
enum { OFFER, FREE_SOURCE, FREE_TARGET };
atomic_int root, ann, dir;
int installed, canceled;

void *issuer(void *p) {
    int s = STAGED, h = 0, offer = OFFER;
    if (atomic_compare_exchange_strong(&ann, &s, ARMED))
        installed = atomic_compare_exchange_strong(&root, &h, 2);
    atomic_compare_exchange_strong(&dir, &offer, installed ? FREE_SOURCE : FREE_TARGET);
    return 0;
}
void *competitor(void *p) {
    int h = 0;
    if (!atomic_compare_exchange_strong(&root, &h, 1)) return 0;
    atomic_thread_fence(memory_order_seq_cst);
    int s = atomic_load_explicit(&ann, memory_order_relaxed);
    atomic_thread_fence(memory_order_seq_cst);
    if (s != STAGED) return 0;
    canceled = atomic_compare_exchange_strong(&ann, &s, CANCELED);
    if (canceled) {
        h = 1;
        assert(atomic_compare_exchange_strong(&root, &h, 0));
    }
    return 0;
}
void *helper(void *p) {
    if (atomic_load(&dir) != OFFER) return 0;
    int h = atomic_load(&root), offer = OFFER;
    if (h != 0 || atomic_load(&ann) == CANCELED)
        atomic_compare_exchange_strong(&dir, &offer, h == 2 ? FREE_SOURCE : FREE_TARGET);
    return 0;
}
int main(void) {
    pthread_t t[3];
    pthread_create(t, 0, issuer, 0);
    pthread_create(t+1, 0, competitor, 0);
    pthread_create(t+2, 0, helper, 0);
    for (int i=0; i<3; i++) pthread_join(t[i], 0);
    assert(!(installed && canceled));
    assert(dir == (installed ? FREE_SOURCE : FREE_TARGET));
    assert(root == (installed ? 2 : canceled ? 0 : 1));
    return 0;
}
