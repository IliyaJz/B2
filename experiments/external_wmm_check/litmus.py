from pathlib import Path
import subprocess, sys, csv
sys.path.insert(0, '../../B2-Stage-2C/litmus')
from rc11_checker import build_b2_suite

out = Path('litmus_genmc')
out.mkdir(exist_ok=True)
Path('logs').mkdir(exist_ok=True)
orders = {'sc':'memory_order_seq_cst', 'rlx':'memory_order_relaxed'}
# Add SC witnesses for queries about an otherwise unobservable global order.
def generate(test, case):
    lines = ['#include <pthread.h>', '#include <stdatomic.h>', '#include <assert.h>',
             'atomic_int marker, phase;', 'int before;']
    for e in test.events:
        if e.tid == -1:
            typ = 'int' if e.ord == 'na' else 'atomic_int'
            lines.append(f'{typ} {e.loc} = {e.wval};')
    n = max(e.tid for e in test.events)+1
    for tid in range(n):
        lines.append(f'void *t{tid}(void *arg) {{')
        def emit(code): lines.append('    '+code)
        for e in test.events:
            if e.tid != tid: continue
            name, loc, order = e.eid, e.loc, orders.get(e.ord)
            if (case,name) in [('05a','B_val2'),('05b','B_probe1'),('09b','A_settle'),('09c','A_settle')]:
                emit('atomic_store(&marker, 1);')
            if name == 'I_settle':
                emit('if (!atomic_load(&marker)) return 0;')
            if name in ('H_probe','H_cas'):
                emit('if (H_read != 1) return 0;')
                emit('atomic_store(&marker, 1);')
                emit('if (!atomic_load(&phase)) return 0;')
            if name == 'W_samp':
                emit(f'if (atomic_load_explicit(&A0, {order}) != {2 if case.startswith("08") else 0}) return 0;')
            elif e.ord == 'na':
                if e.kind == 'R': emit(f'volatile int copy = {loc};')
                else: emit(f'{loc} = {e.wval};')
            elif e.kind == 'W': emit(f'atomic_store_explicit(&{loc}, {e.wval}, {order});')
            elif e.kind == 'R': emit(f'int {name} = atomic_load_explicit(&{loc}, {order});')
            elif e.kind == 'F': emit(f'atomic_thread_fence({order});')
            elif case == '08c':
                emit('if (atomic_load_explicit(&A0, memory_order_relaxed) != 1) return 0;')
                emit('atomic_store_explicit(&A0, 2, memory_order_relaxed);')
            else:
                emit(f'int expected_{name} = {e.rval_req};')
                emit(f'if (!atomic_compare_exchange_strong_explicit(&{loc}, &expected_{name}, {e.wval}, {order}, {order})) return 0;')
            if name == 'A_free': emit('before = !atomic_load(&marker);')
            if name == 'I_off2': emit('atomic_store(&phase, 1);')
        if tid == 1:
            if case in ('03','04'): emit('assert(B_val != 1 || B_filt != 0);')
            if case == '05a': emit('bad = B_val1==2 && B_val2==2 && B_filt1==1 && B_probe1==1 && B_filt2==1 && B_probe2==1;')
            if case == '05b': emit('bad = B_val1==2 && (B_probe1==1 || B_filt2==1);')
            if case == '06a': emit('assert(H_probe != 1);')
            if case == '06b': emit('assert(0); // successful CAS with obsolete label')
            if case == '09a': emit('assert(B_val != 1 || B_hint1 != 0);')
            if case in ('09b','09c'): emit('assert(B_val != 1 || B_hint1 != 2 || atomic_load(&marker));')
        lines.extend(['    return 0;','}'])
    lines.insert(5,'int bad;')
    lines.extend(['int main(void) {',f'    pthread_t threads[{n}];'])
    for t in range(n): emit(f'pthread_create(&threads[{t}], 0, t{t}, 0);')
    for t in range(n): emit(f'pthread_join(threads[{t}], 0);')
    if case.startswith('05'): emit('assert(!(before && bad));')
    lines.extend(['    return 0;', '}'])
    return '\n'.join(lines)+'\n'

cases = {t.name.split('-')[1]:t for t in build_b2_suite()}
cases['08c'] = cases['08b']
with open('results.csv','w') as f:
    writer = csv.writer(f)
    writer.writerow(['case','expected','observed','exit'])
    mismatches = []
    for case,t in sorted(cases.items()):
        path = out/f'b2_{case}.c'
        path.write_text(generate(t,case))
        r = subprocess.run(['genmc','--rc11','--disable-estimation','--',str(path)],
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        Path(f'logs/{case}.log').write_text(r.stdout)
        expected = 'clean'
        if case in ('02','08c'):
            expected = 'race'
        elif case in ('04','05a','06b','09b'):
            expected = 'assertion'
        observed = 'unknown'
        if r.returncode == 0 and 'No errors were detected' in r.stdout:
            observed = 'clean'
        elif 'Error: Non-atomic race!' in r.stdout:
            observed = 'race'
        elif 'Error: Safety violation!' in r.stdout:
            observed = 'assertion'
        writer.writerow([case,expected,observed,r.returncode])
        if expected != observed:
            mismatches.append(case)
assert len(cases) == 15 and not mismatches, mismatches
