#!/usr/bin/env python3
"""Compare statement/equation/figure labels and bibliography numbers across the two builds."""
import re,sys
from pathlib import Path
def semantic_labels(filename):
    lines=Path(filename).read_text(encoding="utf-8").splitlines()
    rules=zip([r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}",r"\\bibcite\{([^}]+)\}\{([^}]+)\}"],["labels","bib"])
    result={}
    for pattern,kind in rules:
        result[kind]={m.group(1):m.group(2) for line in lines if (m:=re.match(pattern,line))}
    return result
a=semantic_labels(sys.argv[1]);b=semantic_labels(sys.argv[2])
assert a==b,(a,b)
assert {"th:main", "th:join","th:source","eq:rec","eq:lift","prop:chart","cor:mixed"}<=set(a["labels"])
assert len(a["bib"])>=16
print(f'Matching numbered labels: {len(a["labels"])}; matching bibliography entries: {len(a["bib"])}.')
