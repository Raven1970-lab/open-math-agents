from math import comb,factorial
from pathlib import Path
import json
p=Path(__file__).resolve().parent
co=[1]
for j in range(5):
 co=[(co[t-1] if t else 0)-j*(co[t] if t<len(co) else 0) for t in range(len(co)+1)]
assert co==[0,24,-50,35,-10,1]
assert [comb(32,k).bit_count() for k in range(1,6)]==[1,5,5,7,6]
assert factorial(5)>32 and pow(2,5)==32
rows=json.loads((p/'fiber325'/'r269_all325.json').read_bytes())['rows']
assert [x['i'] for x in rows[:25] if x['k25'] and not x['parity']]==[1655,2348,6506,9971,12050,12743,14129]
assert [x['i'] for x in rows[:25] if x['k25'] and x['parity']]==[5813,8585,15515,16208]
a=[x for x in map(json.loads,(p/'search.jsonl').read_bytes().splitlines()) if x['i']==600]
assert [x['mask'].bit_count()%2 for x in a]==[1,1,1,1,0]
assert all(42567525%n==0 for n in [693,17325,225225,6081075,42567525])
print('Width example and both zero-child progression records checked.')
