import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import time, sys
from designs import *
t=time.time(); r=run_pk(1); print("PK", r["abort"], r.get("bit"), r.get("map"), r.get("claims"), [k["valid"] for k in r.get("keys",[])], round(time.time()-t,1))
t=time.time(); r=run_pf(2); print("PF", r["abort"], r.get("bit"), r.get("map"), r.get("claims"), [k["valid"] for k in r.get("keys",[])], round(time.time()-t,1))
