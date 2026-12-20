from concurrent.futures import ThreadPoolExecutor
from subprocess import check_output,check_call
from pathlib import Path
from tempfile import TemporaryDirectory
d=Path(__file__).parent
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'blocks'
    check_call(['g++','-O3','-std=c++17',str(d/'blocks.cpp'),'-lgmpxx','-lgmp','-o',exe])
    def test(i):
        lo,hi=i*1000000+1,(i+1)*1000000
        result=check_output([exe,str(lo),str(hi)],text=True).strip()
        assert result.startswith(f'{lo} {hi} ')
        return result
    with ThreadPoolExecutor(5) as pool:
        for record in pool.map(test,range(5,32)):
            print(record,flush=True)
