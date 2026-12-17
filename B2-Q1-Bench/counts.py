import csv
for file in ('cpu64','cpu32','control','equal'):
    rows=list(csv.DictReader(open('results/'+file+'.csv')))
    measured=[r for r in rows if r['seed']!='0']
    assert all(r['ok']=='1' and int(r['P'])>int(r['f']) and 0<=int(r['d_case'])<=int(r['P']) for r in rows)
    if file in ('control','equal'):
        assert all(int(r['slots'])==(7 if file=='control' else 11) for r in rows if r['policy'] in ('Retention','Separate','Combined'))
    print(file,len(rows),len(measured),sum(int(r['ops']) for r in measured),sum(int(r['writes']) for r in measured))
