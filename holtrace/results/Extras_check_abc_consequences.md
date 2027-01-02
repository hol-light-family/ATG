# The run of `Extras/check_abc_consequences.ml`

The tables of `python3 -I holtrace/results_table.py WORK_DIR/run/Extras_check_abc_consequences`.

| step | cpu time | peak memory |
| --- | --- | --- |
| traced load (one session) | 1 h 31 min | 2.6 GiB |
| replay of the segments (one session) | 25 min | 1.8 GiB |
| C checker, all 50 segments (a segment: 0 to 2 s) | 43 s | 0.7 GiB (largest segment) |
| link check (all its processes) | 363 s | 0.3 GiB (largest process) |

| segment | bytes | lines | types | terms | inferences | type definitions | C checker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 51,585,724 | 7,485,737 | 14,658 | 3,544,645 | 1,959,319 | 19 | verified |
| 2 | 50,695,084 | 7,378,813 | 21,725 | 3,507,588 | 1,923,441 | 15 | verified |
| 3 | 50,380,768 | 7,342,929 | 22,165 | 3,517,271 | 1,900,790 | 12 | verified |
| 4 | 50,366,208 | 7,389,617 | 15,448 | 3,473,565 | 1,949,193 | 14 | verified |
| 5 | 51,271,175 | 7,347,824 | 17,027 | 3,483,571 | 1,922,659 | 13 | verified |
| 6 | 50,680,418 | 7,330,235 | 35,168 | 3,543,969 | 1,874,358 | 21 | verified |
| 7 | 50,775,068 | 7,279,305 | 28,734 | 3,586,166 | 1,830,884 | 19 | verified |
| 8 | 50,498,501 | 7,417,200 | 27,189 | 3,526,447 | 1,930,836 | 18 | verified |
| 9 | 50,730,859 | 7,427,864 | 26,388 | 3,527,964 | 1,935,695 | 15 | verified |
| 10 | 51,408,110 | 7,230,455 | 22,498 | 3,393,415 | 1,906,549 | 18 | verified |
| 11 | 50,480,475 | 7,125,743 | 24,791 | 3,308,287 | 1,895,618 | 18 | verified |
| 12 | 51,009,599 | 6,856,151 | 26,099 | 3,217,470 | 1,805,460 | 17 | verified |
| 13 | 50,912,345 | 7,375,458 | 28,122 | 3,584,161 | 1,880,603 | 16 | verified |
| 14 | 50,775,494 | 7,314,393 | 21,707 | 3,454,676 | 1,918,092 | 18 | verified |
| 15 | 50,787,638 | 7,279,594 | 25,589 | 3,487,825 | 1,881,941 | 15 | verified |
| 16 | 51,031,272 | 7,232,482 | 16,087 | 3,908,610 | 1,652,294 | 20 | verified |
| 17 | 50,533,859 | 7,119,224 | 24,040 | 3,342,971 | 1,875,280 | 19 | verified |
| 18 | 50,461,431 | 7,021,852 | 16,607 | 3,344,691 | 1,829,803 | 16 | verified |
| 19 | 50,257,661 | 7,058,423 | 10,773 | 3,770,355 | 1,638,061 | 15 | verified |
| 20 | 50,081,833 | 7,235,879 | 10,741 | 3,489,996 | 1,867,160 | 15 | verified |
| 21 | 65,542,586 | 8,520,375 | 809 | 5,871,423 | 1,324,056 | 14 | verified |
| 22 | 87,444,554 | 12,116,218 | 595 | 8,406,902 | 1,854,359 | 13 | verified |
| 23 | 50,224,570 | 7,077,182 | 5,650 | 4,391,386 | 1,339,702 | 16 | verified |
| 24 | 50,232,400 | 7,267,217 | 18,779 | 3,465,315 | 1,890,617 | 10 | verified |
| 25 | 50,470,980 | 7,184,456 | 19,086 | 3,429,780 | 1,867,028 | 10 | verified |
| 26 | 50,185,290 | 7,094,914 | 24,272 | 3,429,739 | 1,819,802 | 16 | verified |
| 27 | 50,044,109 | 7,075,034 | 28,706 | 3,519,542 | 1,762,887 | 18 | verified |
| 28 | 51,894,973 | 7,214,288 | 28,317 | 3,497,991 | 1,843,039 | 15 | verified |
| 29 | 50,415,767 | 7,113,976 | 51,303 | 3,543,308 | 1,759,091 | 16 | verified |
| 30 | 50,218,660 | 6,954,936 | 23,700 | 3,394,931 | 1,767,805 | 18 | verified |
| 31 | 52,074,480 | 7,283,176 | 35,837 | 3,559,880 | 1,841,664 | 24 | verified |
| 32 | 56,649,337 | 7,881,717 | 43,017 | 3,830,532 | 1,998,938 | 28 | verified |
| 33 | 50,742,368 | 7,010,053 | 49,262 | 3,500,868 | 1,728,895 | 21 | verified |
| 34 | 55,817,212 | 7,726,340 | 47,400 | 3,815,106 | 1,927,096 | 30 | verified |
| 35 | 55,386,109 | 7,566,850 | 22,691 | 3,656,659 | 1,939,303 | 28 | verified |
| 36 | 55,402,302 | 7,669,320 | 21,808 | 3,750,022 | 1,944,430 | 21 | verified |
| 37 | 56,300,837 | 7,690,433 | 23,317 | 3,816,430 | 1,920,546 | 29 | verified |
| 38 | 55,159,592 | 7,617,126 | 22,725 | 3,732,130 | 1,927,109 | 28 | verified |
| 39 | 58,872,327 | 8,125,126 | 24,446 | 3,929,183 | 2,079,055 | 27 | verified |
| 40 | 107,893,222 | 14,837,902 | 27,707 | 9,299,174 | 2,752,078 | 36 | verified |
| 41 | 54,373,087 | 7,375,189 | 13,919 | 4,373,594 | 1,490,784 | 17 | verified |
| 42 | 52,485,390 | 7,257,939 | 11,065 | 4,795,013 | 1,225,311 | 14 | verified |
| 43 | 54,315,466 | 7,377,581 | 32,157 | 4,054,819 | 1,641,887 | 38 | verified |
| 44 | 71,068,627 | 9,687,120 | 9,607 | 6,529,548 | 1,573,822 | 33 | verified |
| 45 | 56,425,708 | 7,865,617 | 28,082 | 4,288,968 | 1,769,671 | 39 | verified |
| 46 | 67,734,707 | 9,386,727 | 14,324 | 6,106,674 | 1,631,494 | 30 | verified |
| 47 | 59,355,208 | 8,338,704 | 3,642 | 5,776,214 | 1,279,379 | 20 | verified |
| 48 | 52,779,623 | 7,281,068 | 22,966 | 4,150,460 | 1,551,447 | 43 | verified |
| 49 | 60,086,615 | 8,159,654 | 20,691 | 4,264,415 | 1,934,219 | 33 | verified |
| 50 | 833,853 | 128,397 | 865 | 64,271 | 31,620 | 14 | verified |
| all | 2,705,153,481 | 379,133,813 | 1,112,301 | 200,257,920 | 88,795,170 | 1,032 | 50 of 50 |

| segment | alive | named | linked | axioms | constants matched | new | types matched | new | cpu |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 8,109 | 7,795 | 0 | 3 | 263 | 13 | 19 | 0 | 17 s |
| 2 | 4,356 | 2,617 | 1,427 | 1 | 217 | 64 | 13 | 2 | 17 s |
| 3 | 3,575 | 1,912 | 1,374 | 2 | 215 | 48 | 10 | 2 | 19 s |
| 4 | 3,482 | 2,217 | 977 | 1 | 163 | 96 | 12 | 2 | 17 s |
| 5 | 4,075 | 1,907 | 1,847 | 1 | 257 | 37 | 13 | 0 | 19 s |
| 6 | 4,605 | 2,381 | 1,779 | 1 | 330 | 72 | 21 | 0 | 22 s |
| 7 | 4,760 | 2,636 | 1,751 | 1 | 283 | 51 | 19 | 0 | 96 s |
| 8 | 4,767 | 1,891 | 2,492 | 1 | 334 | 13 | 18 | 0 | 21 s |
| 9 | 4,832 | 2,121 | 2,352 | 1 | 309 | 19 | 15 | 0 | 22 s |
| 10 | 4,492 | 1,443 | 2,666 | 1 | 331 | 15 | 18 | 0 | 25 s |
| 11 | 4,508 | 1,428 | 2,686 | 1 | 340 | 17 | 18 | 0 | 26 s |
| 12 | 4,766 | 1,661 | 2,668 | 1 | 386 | 16 | 17 | 0 | 28 s |
| 13 | 4,004 | 1,968 | 1,696 | 1 | 266 | 41 | 15 | 1 | 24 s |
| 14 | 4,972 | 1,825 | 2,717 | 1 | 384 | 9 | 18 | 0 | 23 s |
| 15 | 5,331 | 2,297 | 2,604 | 1 | 375 | 24 | 15 | 0 | 23 s |
| 16 | 8,086 | 3,196 | 4,225 | 1 | 582 | 43 | 20 | 0 | 21 s |
| 17 | 5,538 | 1,652 | 3,330 | 1 | 498 | 19 | 19 | 0 | 26 s |
| 18 | 4,937 | 947 | 3,588 | 2 | 364 | 4 | 16 | 0 | 23 s |
| 19 | 5,644 | 1,172 | 4,071 | 1 | 339 | 31 | 15 | 0 | 20 s |
| 20 | 4,844 | 821 | 3,601 | 1 | 337 | 54 | 15 | 0 | 24 s |
| 21 | 2,559 | 30 | 2,346 | 0 | 155 | 0 | 14 | 0 | 25 s |
| 22 | 2,302 | 2 | 2,143 | 0 | 131 | 0 | 13 | 0 | 36 s |
| 23 | 4,069 | 741 | 3,019 | 1 | 243 | 33 | 15 | 1 | 20 s |
| 24 | 3,388 | 1,888 | 1,182 | 2 | 215 | 81 | 10 | 0 | 19 s |
| 25 | 3,525 | 1,533 | 1,666 | 2 | 275 | 29 | 10 | 0 | 25 s |
| 26 | 3,684 | 1,298 | 1,963 | 2 | 344 | 45 | 16 | 0 | 21 s |
| 27 | 3,137 | 1,011 | 1,654 | 1 | 390 | 45 | 18 | 0 | 23 s |
| 28 | 4,202 | 1,901 | 1,831 | 2 | 379 | 59 | 15 | 0 | 23 s |
| 29 | 3,225 | 1,182 | 1,566 | 1 | 357 | 87 | 16 | 0 | 34 s |
| 30 | 3,546 | 694 | 2,333 | 1 | 462 | 20 | 18 | 0 | 25 s |
| 31 | 7,027 | 4,130 | 2,304 | 1 | 483 | 176 | 20 | 4 | 24 s |
| 32 | 13,394 | 10,291 | 2,365 | 1 | 508 | 173 | 23 | 5 | 24 s |
| 33 | 4,568 | 2,132 | 2,072 | 1 | 395 | 113 | 20 | 1 | 27 s |
| 34 | 12,389 | 9,641 | 1,879 | 1 | 618 | 190 | 27 | 3 | 24 s |
| 35 | 11,550 | 8,893 | 1,875 | 1 | 567 | 158 | 28 | 0 | 22 s |
| 36 | 11,241 | 8,629 | 2,017 | 1 | 511 | 99 | 21 | 0 | 22 s |
| 37 | 12,581 | 9,593 | 2,172 | 1 | 679 | 78 | 29 | 0 | 24 s |
| 38 | 10,906 | 8,052 | 2,182 | 1 | 600 | 105 | 25 | 3 | 23 s |
| 39 | 16,106 | 13,386 | 1,923 | 1 | 574 | 168 | 26 | 1 | 25 s |
| 40 | 10,635 | 6,864 | 3,044 | 1 | 381 | 284 | 23 | 13 | 64 s |
| 41 | 9,257 | 6,107 | 2,731 | 1 | 258 | 126 | 16 | 1 | 42 s |
| 42 | 4,322 | 1,238 | 2,620 | 1 | 346 | 89 | 14 | 0 | 52 s |
| 43 | 10,527 | 6,830 | 2,838 | 1 | 561 | 221 | 27 | 11 | 34 s |
| 44 | 3,616 | 320 | 2,777 | 1 | 480 | 36 | 33 | 0 | 50 s |
| 45 | 13,002 | 9,224 | 2,959 | 1 | 501 | 239 | 28 | 11 | 41 s |
| 46 | 6,316 | 2,740 | 2,939 | 1 | 488 | 88 | 27 | 3 | 55 s |
| 47 | 2,714 | 89 | 2,284 | 1 | 300 | 0 | 20 | 0 | 44 s |
| 48 | 9,226 | 4,747 | 3,302 | 1 | 855 | 235 | 35 | 8 | 41 s |
| 49 | 10,756 | 6,109 | 3,744 | 1 | 779 | 57 | 33 | 0 | 27 s |
| 50 | 0 | 0 | 383 | 0 | 168 | 0 | 14 | 0 | 1 s |
| all | 313,453 | 173,182 | 115,964 | 55 | 19,576 | 3,720 | 960 | 72 | 1,427 s |

| theorem | sha256 of the statement | sha256 with the definitions | constants | types |
| --- | --- | --- | --- | --- |
| `ABC_APP_NON_WIEFERICH` | `c00b31023f1e..` | `912f14a7b0ed..` | 68 | 6 |
| `ABC_APP_DABROWSKI` | `5c971a7b71a1..` | `4768c3557087..` | 29 | 2 |
| `ABC_APP_BROCARD` | `e6c9b8196321..` | `55cc95d620fc..` | 28 | 2 |
| `ABC_APP_POWERFUL_TRIPLES` | `7cefb2b6e040..` | `31e8daf7cf54..` | 61 | 6 |
| `ABC_APP_ERDOS_WOODS` | `b5f7dfbc370d..` | `feb15cbfe9bc..` | 60 | 6 |
| `ABC_APP_PILLAI` | `24dfdd1b6635..` | `5430b1db7b64..` | 29 | 2 |
| `ABC_APP_HALL_WEAK` | `3bca6b779aae..` | `896157c0b4db..` | 131 | 13 |
| `ABC_APP_FERMAT_CATALAN` | `e6a1c3fb0a82..` | `fc2862d041d9..` | 70 | 6 |
| `ABC_APP_FERMAT_TYPE_CURVES` | `56a06c9d236d..` | `a360f864c81a..` | 68 | 5 |
| `ABC_APP_NAGELL_LJUNGGREN` | `dbd736e118fe..` | `4ff22bc47bc5..` | 30 | 2 |
| `ABC_APP_CONSECUTIVE_FULL` | `1680b86f9dfe..` | `565fc1ea08e0..` | 70 | 6 |
| `ABC_APP_CONSECUTIVE_THREEFULL` | `272bc4d8c24c..` | `a90d43a1e722..` | 61 | 6 |
| `ABC_APP_COCHRANE_DRESSLER` | `e34156c22e8d..` | `cefe067716d7..` | 137 | 14 |
| `ABC_APP_NON_WIEFERICH_COUNT` | `366dfa242c08..` | `82d4ff2572f5..` | 139 | 14 |
| `ABC_APP_POWERFUL_POWER_MINUS_ONE` | `14a208985c51..` | `c530f41f0a20..` | 60 | 6 |
| `ABC_APP_POWERFUL_MERSENNE` | `9f2569e10d5b..` | `de369097d51c..` | 60 | 6 |
| `ABC_APP_POWERFUL_FIBONACCI` | `0004e784ad2f..` | `d04704adc7d0..` | 61 | 6 |
| `ABC_APP_NON_WALL_SUN_SUN_COUNT` | `c76ecfc721c1..` | `8c92d70af982..` | 136 | 14 |
| `ABC_APP_NON_WALL_SUN_SUN` | `2c714026e876..` | `4ea5895c6e46..` | 62 | 6 |
| `ABC_APP_NON_WIEFERICH_PROGRESSION` | `5495d789c11f..` | `914465994fb4..` | 139 | 14 |

The 20 lines of the traced session; the replay has the same lines, the link check has the same
lines.

```
CORE-STATEMENT ABC_APP_NON_WIEFERICH hypotheses=0 statement_equal=true statement_aconv=true
CORE-STATEMENT ABC_APP_DABROWSKI hypotheses=0 statement_equal=true statement_aconv=true
CORE-STATEMENT ABC_APP_BROCARD hypotheses=0 statement_equal=true statement_aconv=true
CORE-STATEMENT ABC_APP_POWERFUL_TRIPLES hypotheses=0 statement_equal=true statement_aconv=true
CORE-STATEMENT ABC_APP_ERDOS_WOODS hypotheses=0 statement_equal=true statement_aconv=true
CORE-STATEMENT ABC_APP_PILLAI hypotheses=0 statement_equal=true statement_aconv=true
CORE-STATEMENT ABC_APP_FERMAT_CATALAN hypotheses=0 statement_equal=true statement_aconv=true
CORE-STATEMENT ABC_APP_NAGELL_LJUNGGREN hypotheses=0 statement_equal=true statement_aconv=true
CORE-STATEMENT ABC_APP_CONSECUTIVE_FULL hypotheses=0 statement_equal=true statement_aconv=true
CORE-STATEMENT ABC_APP_CONSECUTIVE_THREEFULL hypotheses=0 statement_equal=true statement_aconv=true
CORE-STATEMENT ABC_APP_POWERFUL_POWER_MINUS_ONE hypotheses=0 statement_equal=true
    statement_aconv=true
CORE-STATEMENT ABC_APP_POWERFUL_MERSENNE hypotheses=0 statement_equal=true statement_aconv=true
HEADLINES listed=20 same=20 different=0 missing=0 with_hypotheses=0 lines_of_the_traced_session=20
    over_the_core=12 core_statements=12 core_different=0
AXIOM exists f. ONE_ONE f /\ ~ONTO f
AXIOM forall P x. P x ==> P ((@) P)
AXIOM forall t. (\x. t x) = t
REPLAY-DONE ok=true segments=50 axioms=3 definitions=3983 typedef_thms=182 headlines_ok=true
    cpu=1530.5 rss_kb=538532 hwm_kb=1860356
```
