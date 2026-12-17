"""Build the continuous paper and companion with two-column LaTeX and vector figures."""
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
VERSION='0.2.0'
TITLE='What Can a Dark Market Leave Undecided? Private policies, deferred allocation, and the cost of observation'
DOI='10.5281/zenodo.25311238'
STEM='dark-coordination-v'+VERSION
TRAIL='research-trail-v'+VERSION
ENV=dict(os.environ, SOURCE_DATE_EPOCH='1797465600', FORCE_SOURCE_DATE='1', TZ='UTC')

def build(out):
    out=Path(out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as t:
        dest=Path(t)
        for src in ('paper.tex','abstract.tex','supplement.tex','dispatch.tex','underwriting.tex','hazards.tex','intervention.tex','recovery.tex','additional.tex'):
            shutil.copyfile(HERE/src,dest/src)
        if (HERE/'portfolios.pdf').exists() and (HERE/'traffic.pdf').exists():
            for diagram in ('portfolios','traffic'):
                shutil.copyfile(HERE/(diagram+'.pdf'),dest/(diagram+'.pdf'))
        else:
            subprocess.run([sys.executable,'-B',str(HERE/'figures.py'),str(dest)],env=ENV,check=True)
        for main,key in [('paper',STEM),('supplement',TRAIL)]:
            for _ in range(3):
                result = subprocess.run(['pdflatex','-no-shell-escape','-interaction=nonstopmode',
                                         '-halt-on-error', main+'.tex'],cwd=dest,env=ENV,
                                        stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                if result.returncode:
                    raise SystemExit(result.stdout.decode(errors='replace')[-1650:])
            log = (dest/(main+'.log')).read_text(errors='replace')
            issues=[s for s in log.splitlines() if any(flag in s for flag in
                     ('LaTeX Warning:', 'Overfull', 'Underfull', 'Missing character:', 'Package balance Warning'))]
            if issues:print(main, *issues, sep='\n')
            if any('Underfull' not in s for s in issues):raise SystemExit('Review TeX log before release')
            for s in log.splitlines():
                if 'Output written' in s:print(s)
            shutil.copyfile(dest/(main+'.pdf'),out/(key+'.pdf'))
        for d in ('traffic.pdf','portfolios.pdf'):
            shutil.copyfile(dest/d,out/d)

if __name__ == '__main__':
    build(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'build')
