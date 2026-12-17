"""Compile the experiment register from independent, scope-labelled records."""
import csv
from pathlib import Path
here=Path(__file__).resolve().parent
families=[
 ('legacy','Earlier Qwen and private arithmetic studies'),
 ('linear','Encrypted linear algebra and setup'),
 ('accelerators','Accelerators, scheduling and encrypted verification'),
 ('service','Execution, transport and recovery on the smaller model'),
 ('compiler','Semisymbolic execution, compiler and codes'),
 ('dynamics','Recurrence, history and nonlinearities'),
 ('head','Readout and membership evidence'),
 ('evidence','Block checks and observable state'),
 ('masks','Masks, memory and communication'),
 ('hidden','Public checks of private values'),
 ('decisions','Decisions and variational certificates'),
 ('interfaces','Alternative semantics and control experiments'),
 ('frequency','Frequency probes, localization and gluing')]
def esc(s):
    sub={'%':r'\%', '&':r'\&', '_':r'\_', '$':r'\$', '#':r'\#',
         '^':r'\textasciicircum{}','×':r'$\times$','³':r'$^3$','−':r'$-$','–':'--','’':"'",'<':r'$<$','>':r'$>$'}
    return ''.join(sub.get(c,c) for c in s)
def build():
    cats=[];rows=[]
    for file,title in families:
        table=[]
        with (here/'catalog'/(file+'.tsv')).open() as stream:
            for name,result,source in csv.reader(stream,delimiter='\t'):
                tag='E%03d'%(len(rows)+1)
                assert name.strip() and result.strip()
                assert not Path(source).is_absolute() and '..' not in Path(source).parts
                rows.append([tag,file,name,result,source])
                table.append((tag,name,result,source))
        cats.append((file,title,table))
    if len({a[2] for a in rows})!=len(rows):raise ValueError('duplicate name')
    with (here/'experiments.csv').open('w',newline='') as stream:
        csv.writer(stream).writerows([['id','family','study','result','source'],*rows])
    with (here/'register.tex').open('w') as stream:
        def out(s):print(s,file=stream)
        out(r'\section{Experiment register}\label{app:register}')
        out(r'This register contains %d entries drawn from %d families of work. Each entry indexes a result, control or construction with a traceable source. Several use the same checkpoint, inputs or transcript. Counts are neither independent replications nor a census of every exploratory run. The archive file \texttt{experiments.csv} gives a source path for each identifier. The Qwen records in this first group come from the earlier \texttt{zkml-research} project. All other paths are relative to the workshop unless explicitly prefixed. No sensitive captures are included.'%(len(rows),len(families)))
        for i,(file,title,table) in enumerate(cats):
            if i:out(r'\clearpage')
            out(r'\subsection{'+esc(title)+'}')
            out(r'\begingroup\small\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.06}')
            out(r'\begin{tabularx}{\linewidth}{@{}l>{\raggedright\arraybackslash}p{.234\linewidth}>{\raggedright\arraybackslash}X@{}}\toprule')
            out(r'ID & Study & Result and scope\\\midrule')
            for j,(tag,name,res,src) in enumerate(table):
                out(r'\textsf{%s} & \textbf{%s} & %s \\'%(tag,esc(name),esc(res)))
                if j+1<len(table):out(r'\addlinespace[7pt]')
            out(r'\bottomrule\end{tabularx}\endgroup')
            out(r'\par\smallskip\noindent{\footnotesize Source key: \texttt{catalog/'+file+r'.tsv}. Full paths and scope are retained in the accompanying register.}')
    print(len(rows),'records')
if __name__=='__main__':build()
