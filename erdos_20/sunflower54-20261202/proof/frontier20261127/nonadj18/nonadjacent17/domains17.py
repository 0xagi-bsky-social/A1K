"""All support pairs for noncooccurring degree-seventeen sites."""
from pathlib import Path
import sys
H=Path(__file__).resolve().parent; outer=H.parent
sys.path[:0]=[str(outer/'adjacent17'),str(outer)]
import importlib.util
spec=importlib.util.spec_from_file_location('degree17_types',outer/'adjacent17'/'domains17.py')
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
import supports
if __name__=='__main__':
    supports.model=mod.shapes()
    supports.P=H
    supports.generate()
