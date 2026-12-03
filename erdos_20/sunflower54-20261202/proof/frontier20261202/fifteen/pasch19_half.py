"""Align all six physical neighbor links in each nineteen-neighborhood Pasch assignment."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent
s=(p/'pasch_half.py').read_text().replace("if(d<12||d>15)continue","if(d<11||d>15)continue").replace("pasch_half.cpp","pasch19_half.cpp").replace("pasch_words{v}","pasch19_words{v}").replace("pasch_half{v}","pasch19_half{v}").replace("pasch_eight_{v}","pasch19_{v}").replace("for v in (17,18):","for v in [int(sys.argv[1])]:")
exec(compile(s,str(p/'pasch19_half.py'),'exec'),{'__file__':str(p/'pasch19_half.py'),'__name__':'__main__'})
