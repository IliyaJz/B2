"""Replay a prescribed allocation trace and enumerate the final legal moves."""
from itertools import product
import csv
import sys

def replay(roots, budget, tags, designated, extra):
    groups = min(designated, budget) // tags
    capacity = roots + budget + groups + extra
    active = (0, 0)
    idle = set(range(1, roots))
    pins, reservations, forbidden = set(), set(), set()
    transitions = 0

    def moves():
        blocked = idle | pins | reservations | {active[0]}
        return {(x, b) for x in range(capacity) if x not in blocked
                for b in range(tags) if (x, b) not in forbidden}

    def publish(pair):
        nonlocal active, transitions
        assert pair in moves()
        active = pair
        transitions += 1

    # Use a fresh outside slot for each pin, each parked target and each
    # temporary destination. The same destination is recycled within a group.
    fresh = iter(range(roots, capacity))
    for _ in range(budget - groups*tags):
        pins.add(active[0])
        publish((next(fresh), 0))
    for _ in range(groups):
        source = active[0]
        destination = next(fresh)
        for tag in range(tags):
            assert active == (source, tag)
            target = next(fresh)
            assert (target, 0) in moves()
            reservations.add(target)
            forbidden.add(active)
            publish((destination, 0))
            if tag+1 < tags:
                publish((source, tag+1))
    assert len(pins)+len(reservations) == budget
    assert len(reservations) <= designated
    legal = moves()
    assert len(legal) == extra*tags
    return capacity, len(pins), len(reservations), groups, transitions, len(legal)

if __name__ == '__main__':
    writer = csv.writer(sys.stdout)
    writer.writerow('R f T d M pins parked exhausted publications legal_pairs'.split())
    for r,f,t in product((1,2,4),range(9),range(1,6)):
        for d in range(f+2):
            for extra in (0,1):
                writer.writerow([r,f,t,d,*replay(r,f,t,d,extra)])
