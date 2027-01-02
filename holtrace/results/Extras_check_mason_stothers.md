# The run of `Extras/check_mason_stothers.ml`

The tables of `python3 -I holtrace/results_table.py WORK_DIR/run/Extras_check_mason_stothers`.

| step | cpu time | peak memory |
| --- | --- | --- |
| traced load (one session) | 32 min | 2.0 GiB |
| replay of the segments (one session) | 534 s | 1.2 GiB |
| C checker, all 18 segments (a segment: 1 to 1 s) | 15 s | 0.4 GiB (largest segment) |
| link check (all its processes) | 123 s | 0.2 GiB (largest process) |

| segment | bytes | lines | types | terms | inferences | type definitions | C checker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 50,995,153 | 7,404,741 | 16,283 | 3,506,643 | 1,936,985 | 20 | verified |
| 2 | 50,536,639 | 7,402,020 | 18,682 | 3,560,535 | 1,910,144 | 13 | verified |
| 3 | 50,473,690 | 7,403,104 | 23,910 | 3,515,105 | 1,931,001 | 15 | verified |
| 4 | 50,456,341 | 7,358,830 | 14,561 | 3,454,909 | 1,943,622 | 13 | verified |
| 5 | 51,354,987 | 7,128,309 | 15,542 | 3,382,814 | 1,864,033 | 13 | verified |
| 6 | 50,769,486 | 7,415,699 | 36,467 | 3,577,716 | 1,899,463 | 21 | verified |
| 7 | 50,469,290 | 7,249,030 | 27,670 | 3,566,325 | 1,826,386 | 19 | verified |
| 8 | 50,496,088 | 7,409,468 | 28,943 | 3,526,120 | 1,926,206 | 18 | verified |
| 9 | 50,860,772 | 7,444,346 | 26,568 | 3,544,981 | 1,935,320 | 15 | verified |
| 10 | 50,803,564 | 7,195,244 | 22,660 | 3,374,766 | 1,898,181 | 18 | verified |
| 11 | 50,499,546 | 7,100,447 | 24,302 | 3,294,592 | 1,890,088 | 18 | verified |
| 12 | 53,652,462 | 7,201,035 | 27,015 | 3,381,537 | 1,895,375 | 17 | verified |
| 13 | 50,915,359 | 7,359,527 | 26,971 | 3,571,288 | 1,879,706 | 15 | verified |
| 14 | 50,866,625 | 7,294,638 | 21,670 | 3,448,635 | 1,911,278 | 18 | verified |
| 15 | 50,985,989 | 7,278,618 | 25,076 | 3,482,185 | 1,884,391 | 15 | verified |
| 16 | 50,982,827 | 7,218,063 | 16,359 | 3,904,478 | 1,647,073 | 20 | verified |
| 17 | 51,114,469 | 7,168,043 | 24,326 | 3,362,037 | 1,890,102 | 19 | verified |
| 18 | 48,588,604 | 6,779,582 | 16,135 | 3,238,098 | 1,762,673 | 16 | verified |
| all | 914,821,891 | 130,810,744 | 413,140 | 62,692,764 | 33,832,027 | 303 | 18 of 18 |

| segment | alive | named | linked | axioms | constants matched | new | types matched | new | cpu |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 8,167 | 7,844 | 0 | 3 | 263 | 20 | 19 | 1 | 16 s |
| 2 | 3,987 | 2,514 | 1,174 | 2 | 214 | 57 | 12 | 1 | 18 s |
| 3 | 4,312 | 2,086 | 1,888 | 1 | 259 | 48 | 14 | 1 | 19 s |
| 4 | 3,680 | 2,115 | 1,263 | 1 | 186 | 89 | 11 | 2 | 17 s |
| 5 | 4,020 | 1,886 | 1,818 | 1 | 265 | 24 | 13 | 0 | 20 s |
| 6 | 4,634 | 2,589 | 1,609 | 1 | 303 | 90 | 20 | 1 | 21 s |
| 7 | 4,322 | 2,262 | 1,685 | 1 | 283 | 53 | 19 | 0 | 95 s |
| 8 | 4,818 | 1,992 | 2,442 | 1 | 335 | 12 | 18 | 0 | 21 s |
| 9 | 4,841 | 2,156 | 2,326 | 1 | 308 | 20 | 15 | 0 | 22 s |
| 10 | 4,513 | 1,455 | 2,675 | 1 | 331 | 15 | 18 | 0 | 24 s |
| 11 | 4,417 | 1,376 | 2,648 | 1 | 339 | 17 | 18 | 0 | 27 s |
| 12 | 4,920 | 1,732 | 2,750 | 1 | 387 | 16 | 17 | 0 | 29 s |
| 13 | 3,813 | 1,855 | 1,642 | 1 | 261 | 24 | 15 | 0 | 25 s |
| 14 | 4,943 | 1,776 | 2,737 | 1 | 384 | 9 | 18 | 0 | 23 s |
| 15 | 5,624 | 2,574 | 2,615 | 1 | 376 | 28 | 15 | 0 | 23 s |
| 16 | 8,088 | 3,079 | 4,350 | 1 | 580 | 39 | 20 | 0 | 22 s |
| 17 | 5,363 | 1,475 | 3,332 | 1 | 498 | 19 | 19 | 0 | 26 s |
| 18 | 0 | 0 | 3,516 | 2 | 364 | 4 | 16 | 0 | 23 s |
| all | 84,462 | 40,766 | 40,470 | 22 | 5,936 | 584 | 297 | 6 | 473 s |

| theorem | sha256 of the statement | sha256 with the definitions | constants | types |
| --- | --- | --- | --- | --- |
| `MASON_STOTHERS` | `332e5fc5f8d0..` | `c8996d8904b5..` | 95 | 12 |
| `POLYNOMIAL_FERMAT` | `9c88406a7ba9..` | `890f3b456b87..` | 93 | 12 |

The 2 lines of the traced session; the replay has the same lines, the link check has the same lines.

```
HEADLINES listed=2 same=2 different=0 missing=0 with_hypotheses=0 lines_of_the_traced_session=2
    over_the_core=0 core_statements=0 core_different=0
AXIOM exists f. ONE_ONE f /\ ~ONTO f
AXIOM forall P x. P x ==> P ((@) P)
AXIOM forall t. (\x. t x) = t
REPLAY-DONE ok=true segments=18 axioms=3 definitions=847 typedef_thms=50 headlines_ok=true cpu=533.8
    rss_kb=722140 hwm_kb=1233944
```
