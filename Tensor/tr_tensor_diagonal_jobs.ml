(* ------------------------------------------------------------------------- *)
(* Grouping multisets into jobs: a job executed in a local state emits rows  *)
(* tagged by its key, so the executions of a finite set of jobs at distinct  *)
(* keys can be recovered from the aggregate multiset (decoding and           *)
(* summation lemmas, tally). Profiles of capsules and canonical              *)
(* presentations of bounded multisets by monotone vectors of options.        *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - Multisets are count functions                                           *)
(*   (Tensor/tr_tensor_diagonal_grammar_socket.ml).                          *)
(*   tr_tensor_diagonal_jobs_fiber and tr_tensor_diagonal_jobs_total are     *)
(*   plain functions; tr_tensor_diagonal_jobs_total is stated for charge     *)
(*   vectors (functions C->int).                                             *)
(* - The jobs form a set Jb, the states a family of sets State j; a finite   *)
(*   set of jobs is a subset p of Jb; the choices of states are              *)
(*   tr_tensor_diagonal_jobs_choices State p, that is                        *)
(*   cartesian_product p State; tr_tensor_diagonal_jobs_faithful takes Jb    *)
(*   and State (its conditions quantify over them).                          *)
(* - TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_TALLY and _JOBS_FAITHFUL_TALLY_PROD    *)
(*   are stated for real values.                                             *)
(* - A capsule is a triple (key, index, packets) with packets a function     *)
(*   on the numbers up to index (EXTENSIONAL);                               *)
(*   tr_tensor_diagonal_recut_capsule Ks Ps b is the set of capsules.        *)
(* - tr_tensor_diagonal_recut_contents takes the index set; the order        *)
(*   lemmas use the index set of the numbers below n with the number         *)
(*   order, and an explicit linear order le on the type of options           *)
(*   (tr_tensor_diagonal_linear_order le).                                   *)
(* - The file needs Tensor/tr_tensor_diagonal_dsl.ml for                     *)
(*   tr_tensor_diagonal_option_elim (in                                      *)
(*   TR_TENSOR_DIAGONAL_RECUT_TOTAL_CONTENTS and _RECUT_PROD_CONTENTS).      *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 50 of the 53 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/isum.ml";;
needs "Tensor/tr_tensor_diagonal_dsl.ml";;
needs "Tensor/tr_tensor_diagonal_soup.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Grouping.                                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_jobs_fiber = new_definition
 `tr_tensor_diagonal_jobs_fiber (tag:R->K) (s:R->num) k = tr_tensor_diagonal_mfilter (\r. tag r = k) s`;;

let tr_tensor_diagonal_jobs_total = new_definition
 `tr_tensor_diagonal_jobs_total (f:R->C->int) (s:R->num) = \c. tr_tensor_diagonal_misum s (\r. f r c)`;;

let TR_TENSOR_DIAGONAL_JOBS_MEM_FIBER = prove
 (`!(tag:R->K) s k r.
     r IN tr_tensor_diagonal_msupp (tr_tensor_diagonal_jobs_fiber tag s k) <=> r IN tr_tensor_diagonal_msupp s /\ tag r = k`,
  REWRITE_TAC[tr_tensor_diagonal_jobs_fiber; tr_tensor_diagonal_mfilter; tr_tensor_diagonal_msupp;
              IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_JOBS_FIBER_INJECTIVE = prove
 (`!(tag:R->K) x y.
     (!k. tr_tensor_diagonal_jobs_fiber tag x k = tr_tensor_diagonal_jobs_fiber tag y k) ==> x = y`,
  REWRITE_TAC[tr_tensor_diagonal_jobs_fiber; tr_tensor_diagonal_mfilter; FUN_EQ_THM] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_JOBS_FIBER_SUM = prove
 (`!(tag:R->K) (Ix:I->bool) f key k.
     FINITE Ix /\ (!i r. i IN Ix /\ r IN tr_tensor_diagonal_msupp (f i) ==> tag r = key i)
     ==> tr_tensor_diagonal_jobs_fiber tag (\r. nsum Ix (\i. f i r)) k =
         (\r. nsum Ix (\i. if key i = k then f i r else 0))`,
  REWRITE_TAC[tr_tensor_diagonal_jobs_fiber; tr_tensor_diagonal_mfilter; tr_tensor_diagonal_msupp;
              IN_ELIM_THM; FUN_EQ_THM] THEN
  ASM_SMT_TAC[NSUM_EQ; NSUM_EQ_0]);;

let TR_TENSOR_DIAGONAL_JOBS_FIBER_SUM_HIT = prove
 (`!(tag:R->K) (Ix:I->bool) f key i.
     FINITE Ix /\ (!i r. i IN Ix /\ r IN tr_tensor_diagonal_msupp (f i) ==> tag r = key i) /\
     (!i j. i IN Ix /\ j IN Ix /\ key i = key j ==> i = j) /\ i IN Ix
     ==> tr_tensor_diagonal_jobs_fiber tag (\r. nsum Ix (\i. f i r)) (key i) = f i`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_JOBS_FIBER_SUM] THEN
  ASM_SMT_TAC[NSUM_EQ; NSUM_DELTA]);;

let TR_TENSOR_DIAGONAL_JOBS_FIBER_SUM_MISS = prove
 (`!(tag:R->K) (Ix:I->bool) f key k.
     FINITE Ix /\ (!i r. i IN Ix /\ r IN tr_tensor_diagonal_msupp (f i) ==> tag r = key i) /\
     (!i. i IN Ix ==> ~(key i = k))
     ==> tr_tensor_diagonal_jobs_fiber tag (\r. nsum Ix (\i. f i r)) k = tr_tensor_diagonal_mempty`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_JOBS_FIBER_SUM] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_mempty; NSUM_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Jobs and their executions.                                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_jobs_distinct = new_definition
 `tr_tensor_diagonal_jobs_distinct (key:J->K) p <=> !i j. i IN p /\ j IN p /\ key i = key j ==> i = j`;;

let tr_tensor_diagonal_jobs_choices = new_definition
 `tr_tensor_diagonal_jobs_choices (State:J->T->bool) p = cartesian_product p State`;;

let tr_tensor_diagonal_jobs_aggregate = new_definition
 `tr_tensor_diagonal_jobs_aggregate (emit:J->T->R->num) p (c:J->T) =
    \r. nsum p (\j. emit j (c j) r)`;;

let tr_tensor_diagonal_jobs_faithful = new_definition
 `tr_tensor_diagonal_jobs_faithful (Jb:J->bool) (State:J->T->bool) (key:J->K) (tag:R->K)
                   (emit:J->T->R->num) <=>
    (!j s r. j IN Jb /\ s IN State j /\ ~(emit j s r = 0) ==> tag r = key j) /\
    (!j s. j IN Jb /\ s IN State j ==> ~(emit j s = tr_tensor_diagonal_mempty)) /\
    (!j j' s s'. j IN Jb /\ j' IN Jb /\ s IN State j /\ s' IN State j' /\
                 emit j s = emit j' s' ==> j = j') /\
    (!j s s'. j IN Jb /\ s IN State j /\ s' IN State j /\ emit j s = emit j s'
              ==> s = s')`;;

let TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_READ = prove
 (`!(Jb:J->bool) (State:J->T->bool) (key:J->K) (tag:R->K) emit p c j.
     tr_tensor_diagonal_jobs_faithful Jb State key tag emit /\ FINITE p /\ p SUBSET Jb /\
     tr_tensor_diagonal_jobs_distinct key p /\ c IN tr_tensor_diagonal_jobs_choices State p /\ j IN p
     ==> tr_tensor_diagonal_jobs_fiber tag (tr_tensor_diagonal_jobs_aggregate emit p c) (key j) = emit j (c j)`,
  REWRITE_TAC[tr_tensor_diagonal_jobs_faithful; tr_tensor_diagonal_jobs_distinct;
              tr_tensor_diagonal_jobs_choices; tr_tensor_diagonal_jobs_aggregate;
              IN_CARTESIAN_PRODUCT; SUBSET] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tag:R->K`; `p:J->bool`; `\j:J. (emit:J->T->R->num) j ((c:J->T) j)`;
                 `key:J->K`; `j:J`] TR_TENSOR_DIAGONAL_JOBS_FIBER_SUM_HIT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_READ_MISS = prove
 (`!(Jb:J->bool) (State:J->T->bool) (key:J->K) (tag:R->K) emit p c k.
     tr_tensor_diagonal_jobs_faithful Jb State key tag emit /\ FINITE p /\ p SUBSET Jb /\
     c IN tr_tensor_diagonal_jobs_choices State p /\ (!j. j IN p ==> ~(key j = k))
     ==> tr_tensor_diagonal_jobs_fiber tag (tr_tensor_diagonal_jobs_aggregate emit p c) k = tr_tensor_diagonal_mempty`,
  REWRITE_TAC[tr_tensor_diagonal_jobs_faithful; tr_tensor_diagonal_jobs_choices;
              tr_tensor_diagonal_jobs_aggregate; IN_CARTESIAN_PRODUCT; SUBSET] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_JOBS_FIBER_SUM_MISS THEN EXISTS_TAC `key:J->K` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_DETECTS = prove
 (`!(Jb:J->bool) (State:J->T->bool) (key:J->K) (tag:R->K) emit p c j.
     tr_tensor_diagonal_jobs_faithful Jb State key tag emit /\ FINITE p /\ p SUBSET Jb /\
     tr_tensor_diagonal_jobs_distinct key p /\ c IN tr_tensor_diagonal_jobs_choices State p /\ j IN Jb
     ==> (j IN p <=>
          ?s. s IN State j /\
              tr_tensor_diagonal_jobs_fiber tag (tr_tensor_diagonal_jobs_aggregate emit p c) (key j) = emit j s)`,
  ASM_SMT_TAC[tr_tensor_diagonal_jobs_choices; IN_CARTESIAN_PRODUCT;
    TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_READ; tr_tensor_diagonal_jobs_faithful;
    TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_READ_MISS]);;

let TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_PROFILE_EQ = prove
 (`!(Jb:J->bool) (State:J->T->bool) (key:J->K) (tag:R->K) emit p q c d.
     tr_tensor_diagonal_jobs_faithful Jb State key tag emit /\
     FINITE p /\ p SUBSET Jb /\ FINITE q /\ q SUBSET Jb /\
     tr_tensor_diagonal_jobs_distinct key p /\ tr_tensor_diagonal_jobs_distinct key q /\
     c IN tr_tensor_diagonal_jobs_choices State p /\ d IN tr_tensor_diagonal_jobs_choices State q /\
     tr_tensor_diagonal_jobs_aggregate emit p c = tr_tensor_diagonal_jobs_aggregate emit q d
     ==> p = q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `j:J` THEN
  ASM_CASES_TAC `(j:J) IN Jb` THENL [ALL_TAC; ASM SET_TAC[]] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_DETECTS]);;

let TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_CHOICES_INJ = prove
 (`!(Jb:J->bool) (State:J->T->bool) (key:J->K) (tag:R->K) emit p c d.
     tr_tensor_diagonal_jobs_faithful Jb State key tag emit /\ FINITE p /\ p SUBSET Jb /\
     tr_tensor_diagonal_jobs_distinct key p /\
     c IN tr_tensor_diagonal_jobs_choices State p /\ d IN tr_tensor_diagonal_jobs_choices State p /\
     tr_tensor_diagonal_jobs_aggregate emit p c = tr_tensor_diagonal_jobs_aggregate emit p d
     ==> c = d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC [`p:J->bool`; `State:J->T->bool`] THEN
  ASM_REWRITE_TAC[GSYM tr_tensor_diagonal_jobs_choices] THEN
  X_GEN_TAC `j:J` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(emit:J->T->R->num) j ((c:J->T) j) = emit j ((d:J->T) j)` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_READ) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_READ];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_jobs_choices; IN_CARTESIAN_PRODUCT;
    tr_tensor_diagonal_jobs_faithful]);;

let TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_REALIZES = prove
 (`!(Jb:J->bool) (State:J->T->bool) (key:J->K) (tag:R->K) emit m.
     tr_tensor_diagonal_jobs_faithful Jb State key tag emit /\ FINITE Jb /\
     (!k. ~(tr_tensor_diagonal_jobs_fiber tag m k = tr_tensor_diagonal_mempty)
          ==> ?j s. j IN Jb /\ s IN State j /\ key j = k /\
                    emit j s = tr_tensor_diagonal_jobs_fiber tag m k)
     ==> ?p c. p SUBSET Jb /\ tr_tensor_diagonal_jobs_distinct key p /\
               c IN tr_tensor_diagonal_jobs_choices State p /\ tr_tensor_diagonal_jobs_aggregate emit p c = m`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `p = {j:J | j IN Jb /\ ?s:T. s IN State j /\
                   (emit:J->T->R->num) j s = tr_tensor_diagonal_jobs_fiber (tag:R->K) m (key j)}` THEN
  ABBREV_TAC `c = \j:J. if j IN p then (@s:T. s IN State j /\
                   (emit:J->T->R->num) j s = tr_tensor_diagonal_jobs_fiber (tag:R->K) m (key j)) else ARB` THEN
  SUBGOAL_THEN `!j:J. j IN p ==> j IN Jb /\ (c:J->T) j IN State j /\
                      (emit:J->T->R->num) j (c j) = tr_tensor_diagonal_jobs_fiber (tag:R->K) m (key j)`
  (LABEL_TAC "pc") THENL
   [X_GEN_TAC `j:J` THEN DISCH_TAC THEN EXPAND_TAC "c" THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(j:J) IN p` THEN EXPAND_TAC "p" THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (p:J->bool) /\ p SUBSET Jb` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_jobs_distinct (key:J->K) p` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_jobs_distinct; tr_tensor_diagonal_jobs_faithful];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:J->T) IN tr_tensor_diagonal_jobs_choices (State:J->T->bool) p` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_jobs_choices; IN_CARTESIAN_PRODUCT;
     TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`p:J->bool`; `c:J->T`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_JOBS_FIBER_INJECTIVE THEN EXISTS_TAC `tag:R->K` THEN
  X_GEN_TAC `k:K` THEN
  ASM_CASES_TAC `?i:J. i IN p /\ (key:J->K) i = k` THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_READ];
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_READ_MISS) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:K`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:J` (X_CHOOSE_THEN `s:T` STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `~(?i:J. i IN p /\ (key:J->K) i = k)` THEN REWRITE_TAC[] THEN
    EXISTS_TAC `j:J` THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "p" THEN
    ASM_SMT_TAC[]]);;

let TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_TALLY = prove
 (`!(Jb:J->bool) (State:J->T->bool) (key:J->K) (tag:R->K) emit
    (f:(R->num)->real) valid okp okc.
     tr_tensor_diagonal_jobs_faithful Jb State key tag emit /\ FINITE Jb /\
     (!j. j IN Jb ==> FINITE (State j)) /\
     (!p. okp p ==> p SUBSET Jb) /\
     (!m k. valid m /\ ~(tr_tensor_diagonal_jobs_fiber tag m k = tr_tensor_diagonal_mempty)
            ==> ?j s. j IN Jb /\ s IN State j /\ key j = k /\
                      emit j s = tr_tensor_diagonal_jobs_fiber tag m k) /\
     (!p. okp p ==> tr_tensor_diagonal_jobs_distinct key p) /\
     (!p c. p SUBSET Jb /\ tr_tensor_diagonal_jobs_distinct key p /\ c IN tr_tensor_diagonal_jobs_choices State p
            ==> (valid (tr_tensor_diagonal_jobs_aggregate emit p c) <=> okp p /\ okc p c))
     ==> sum {m | valid m} f =
         sum {p | okp p}
             (\p. sum {c | c IN tr_tensor_diagonal_jobs_choices State p /\ okc p c}
                      (\c. f (tr_tensor_diagonal_jobs_aggregate emit p c)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "faith") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "fs") (CONJUNCTS_THEN2 (LABEL_TAC "okp")
    (CONJUNCTS_THEN2 (LABEL_TAC "loc") (CONJUNCTS_THEN2 (LABEL_TAC "dist") (LABEL_TAC "test"))))))) THEN
  SUBGOAL_THEN `FINITE {p:J->bool | okp p}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:J->bool | p SUBSET Jb}` THEN
    ASM_SMT_TAC[FINITE_POWERSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p:J->bool. p SUBSET Jb
                  ==> FINITE p /\ FINITE (tr_tensor_diagonal_jobs_choices (State:J->T->bool) p)`
  (LABEL_TAC "fin") THENL
   [ASM_SMT_TAC[FINITE_SUBSET; tr_tensor_diagonal_jobs_choices; FINITE_CARTESIAN_PRODUCT_FINITE];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SUM_PRODUCT o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  ABBREV_TAC `PC = {p,j | p IN {p:J->bool | okp p} /\
                    j IN {c:J->T | c IN tr_tensor_diagonal_jobs_choices (State:J->T->bool) p /\ okc p c}}` THEN
  SUBGOAL_THEN `!p c. ((p:J->bool),(c:J->T)) IN PC <=>
                      okp p /\ c IN tr_tensor_diagonal_jobs_choices (State:J->T->bool) p /\ okc p c`
  (LABEL_TAC "PC") THENL
   [EXPAND_TAC "PC" THEN REWRITE_TAC[IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `{m:R->num | valid m} =
                IMAGE (\x. tr_tensor_diagonal_jobs_aggregate (emit:J->T->R->num) (FST x) (SND x))
                      (PC:(J->bool)#(J->T)->bool)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM] THEN
    X_GEN_TAC `m:R->num` THEN ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_REALIZES) THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_PROFILE_EQ;
     TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_CHOICES_INJ];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; o_THM]);;

let TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_TALLY_PROD = prove
 (`!(Jb:J->bool) (State:J->T->bool) (key:J->K) (tag:R->K) emit
    (wt:(R->num)->real) valid okp factor weight.
     tr_tensor_diagonal_jobs_faithful Jb State key tag emit /\ FINITE Jb /\
     (!j. j IN Jb ==> FINITE (State j)) /\
     (!p. okp p ==> p SUBSET Jb) /\
     (!m k. valid m /\ ~(tr_tensor_diagonal_jobs_fiber tag m k = tr_tensor_diagonal_mempty)
            ==> ?j s. j IN Jb /\ s IN State j /\ key j = k /\
                      emit j s = tr_tensor_diagonal_jobs_fiber tag m k) /\
     (!p. okp p ==> tr_tensor_diagonal_jobs_distinct key p) /\
     (!p c. p SUBSET Jb /\ tr_tensor_diagonal_jobs_distinct key p /\ c IN tr_tensor_diagonal_jobs_choices State p
            ==> (valid (tr_tensor_diagonal_jobs_aggregate emit p c) <=> okp p)) /\
     (!p c. p SUBSET Jb /\ c IN tr_tensor_diagonal_jobs_choices State p
            ==> wt (tr_tensor_diagonal_jobs_aggregate emit p c) =
                factor p * product p (\j. weight j (c j)))
     ==> sum {m | valid m} wt =
         sum {p | okp p}
             (\p. factor p * product p (\j. sum (State j) (\s. weight j s)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "okp")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wt")))))))) THEN
  MP_TAC(ISPECL [`Jb:J->bool`; `State:J->T->bool`; `key:J->K`; `tag:R->K`;
                 `emit:J->T->R->num`; `wt:(R->num)->real`; `valid:(R->num)->bool`;
                 `okp:(J->bool)->bool`; `\(p:J->bool) (c:J->T). T`]
    TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_TALLY) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `p:J->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum (cartesian_product p (State:J->T->bool))
        (\c. (factor:(J->bool)->real) p * product p (\j. (weight:J->T->real) j (c j)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM tr_tensor_diagonal_jobs_choices; SET_RULE `{x | x IN (s:(J->T)->bool)} = s`] THEN
    ASM_SMT_TAC[SUM_EQ];
    REWRITE_TAC[SUM_LMUL] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GSOCK_PRODUCT_SUM; FINITE_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* Profiles of capsules.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_capsule = new_definition
 `tr_tensor_diagonal_recut_capsule (Ks:K->bool) (Ps:P->bool) b =
    {(k,i,f) | k IN Ks /\ i < b /\
               f IN cartesian_product {j:num | j < i + 1} (\j. Ps)}`;;

let tr_tensor_diagonal_recut_capsule_key = new_definition
 `tr_tensor_diagonal_recut_capsule_key (x:K#num#(num->P)) = FST x`;;

let tr_tensor_diagonal_recut_capsule_index = new_definition
 `tr_tensor_diagonal_recut_capsule_index (x:K#num#(num->P)) = FST (SND x)`;;

let tr_tensor_diagonal_recut_capsule_packets = new_definition
 `tr_tensor_diagonal_recut_capsule_packets (x:K#num#(num->P)) = SND (SND x)`;;

let tr_tensor_diagonal_recut_capsule_slots = new_definition
 `tr_tensor_diagonal_recut_capsule_slots (x:K#num#(num->P)) = {j:num | j < tr_tensor_diagonal_recut_capsule_index x + 1}`;;

let tr_tensor_diagonal_recut_capsule_length = new_definition
 `tr_tensor_diagonal_recut_capsule_length (x:K#num#(num->P)) = tr_tensor_diagonal_recut_capsule_index x + 1`;;

let tr_tensor_diagonal_recut_capsule_volume = new_definition
 `tr_tensor_diagonal_recut_capsule_volume (p:K#num#(num->P)->bool) =
    nsum p tr_tensor_diagonal_recut_capsule_length`;;

let tr_tensor_diagonal_recut_capsule_serialize = new_definition
 `tr_tensor_diagonal_recut_capsule_serialize (x:K#num#(num->P)) =
    tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_recut_capsule_slots x)
      (\j. (tr_tensor_diagonal_recut_capsule_key x, j, tr_tensor_diagonal_recut_capsule_packets x j))`;;

let TR_TENSOR_DIAGONAL_RECUT_CAPSULE_SERIALIZE_CARD = prove
 (`!x:K#num#(num->P).
     tr_tensor_diagonal_mcard (tr_tensor_diagonal_recut_capsule_serialize x) = tr_tensor_diagonal_recut_capsule_length x`,
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_capsule_serialize; tr_tensor_diagonal_recut_capsule_slots;
    tr_tensor_diagonal_recut_capsule_length; TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB; FINITE_NUMSEG_LT;
    CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_RECUT_CAPSULE_SERIALIZE_INJ = prove
 (`!(Ks:K->bool) (Ps:P->bool) b x y.
     x IN tr_tensor_diagonal_recut_capsule Ks Ps b /\ y IN tr_tensor_diagonal_recut_capsule Ks Ps b /\
     tr_tensor_diagonal_recut_capsule_serialize x = tr_tensor_diagonal_recut_capsule_serialize y
     ==> x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_capsule; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `k:K` (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `f:num->P` STRIP_ASSUME_TAC)))
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `k':K` (X_CHOOSE_THEN `i':num` (X_CHOOSE_THEN `f':num->P` STRIP_ASSUME_TAC)))
      MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `i:num = i'` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_CAPSULE_SERIALIZE_CARD;
     tr_tensor_diagonal_recut_capsule_length; tr_tensor_diagonal_recut_capsule_index];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `tr_tensor_diagonal_msupp:(K#num#P->num)->K#num#P->bool`) THEN
  SIMP_TAC[tr_tensor_diagonal_recut_capsule_serialize; tr_tensor_diagonal_recut_capsule_slots;
    TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP; FINITE_NUMSEG_LT; tr_tensor_diagonal_recut_capsule_key;
    tr_tensor_diagonal_recut_capsule_index; tr_tensor_diagonal_recut_capsule_packets; EXTENSION;
    IN_IMAGE; IN_ELIM_THM; PAIR_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j. j < i' + 1 ==> (k:K) = k' /\ (f:num->P) j = f' j` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[FUN_EQ_THM; IN_CARTESIAN_PRODUCT; TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL]);;

let TR_TENSOR_DIAGONAL_JOBSL_CAPSULE_FINITE = prove
 (`!(Ks:K->bool) (Ps:P->bool) b.
     FINITE Ks /\ FINITE Ps ==> FINITE (tr_tensor_diagonal_recut_capsule Ks Ps b)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `(Ks:K->bool) CROSS
              {i,f | i IN {i:num | i < b} /\ f IN cartesian_product {j:num | j < i + 1} (\j. (Ps:P->bool))}` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_PRODUCT_DEPENDENT; FINITE_NUMSEG_LT;
      FINITE_CARTESIAN_PRODUCT_FINITE];
    REWRITE_TAC[tr_tensor_diagonal_recut_capsule; SUBSET; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS;
                IN_ELIM_PAIR_THM; PAIR_EQ] THEN
    MESON_TAC[]]);;

let TR_TENSOR_DIAGONAL_JOBSL_SERIALIZE_SUPP = prove
 (`!(Ks:K->bool) (Ps:P->bool) b x r.
     x IN tr_tensor_diagonal_recut_capsule Ks Ps b /\
     r IN tr_tensor_diagonal_msupp (tr_tensor_diagonal_recut_capsule_serialize x)
     ==> r IN Ks CROSS ({i | i < b} CROSS Ps) /\ FST r = tr_tensor_diagonal_recut_capsule_key x`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[tr_tensor_diagonal_recut_capsule_serialize; tr_tensor_diagonal_recut_capsule_slots;
    TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP; FINITE_NUMSEG_LT; tr_tensor_diagonal_recut_capsule;
    IN_ELIM_THM; IN_IMAGE] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_recut_capsule_index; tr_tensor_diagonal_recut_capsule_key;
    tr_tensor_diagonal_recut_capsule_packets; IN_CROSS;
    IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_DIAGONAL_JOBSL_CAPSULE_FAITHFUL = prove
 (`!(Ks:K->bool) (Ps:P->bool) b.
     tr_tensor_diagonal_jobs_faithful (tr_tensor_diagonal_recut_capsule Ks Ps b) (\x. (:1))
       tr_tensor_diagonal_recut_capsule_key (FST:K#num#P->K)
       (\x u. tr_tensor_diagonal_recut_capsule_serialize x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_jobs_faithful; IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Ks:K->bool`; `Ps:P->bool`; `b:num`; `j:K#num#(num->P)`; `r:K#num#P`]
      TR_TENSOR_DIAGONAL_JOBSL_SERIALIZE_SUPP) THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `tr_tensor_diagonal_mcard:(K#num#P->num)->num`) THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_RECUT_CAPSULE_SERIALIZE_CARD;
      tr_tensor_diagonal_recut_capsule_length; tr_tensor_diagonal_mcard; tr_tensor_diagonal_mempty;
      tr_tensor_diagonal_msupp; EMPTY_GSPEC; NSUM_CLAUSES] THEN ARITH_TAC;
    MESON_TAC[TR_TENSOR_DIAGONAL_RECUT_CAPSULE_SERIALIZE_INJ];
    MESON_TAC[one]]);;

let TR_TENSOR_DIAGONAL_RECUT_CAPSULE_PROFILE_BOUND = prove
 (`!(Ks:K->bool) (Ps:P->bool) b Q t.
     FINITE Ks /\ FINITE Ps /\
     (!p. Q p ==> p SUBSET tr_tensor_diagonal_recut_capsule Ks Ps b /\
                  tr_tensor_diagonal_jobs_distinct tr_tensor_diagonal_recut_capsule_key p /\
                  tr_tensor_diagonal_recut_capsule_volume p <= t)
     ==> FINITE {p | Q p} /\
         CARD {p | Q p} <= (CARD Ks * (b * CARD Ps) + 1) EXP t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Q"))) THEN
  ABBREV_TAC `X = (Ks:K->bool) CROSS ({i:num | i < b} CROSS (Ps:P->bool))` THEN
  SUBGOAL_THEN `FINITE (X:K#num#P->bool) /\ CARD X = CARD (Ks:K->bool) * (b * CARD (Ps:P->bool))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  ABBREV_TAC `enc = \p:(K#num#(num->P))->bool. \r:K#num#P.
                      nsum p (\x. tr_tensor_diagonal_recut_capsule_serialize x r)` THEN
  SUBGOAL_THEN `!p. Q p ==> FINITE (p:(K#num#(num->P))->bool) /\
                            p SUBSET tr_tensor_diagonal_recut_capsule Ks Ps b`
  (LABEL_TAC "fp") THENL
   [ASM_SMT_TAC[FINITE_SUBSET; TR_TENSOR_DIAGONAL_JOBSL_CAPSULE_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN `!p q. Q p /\ Q q /\ (enc:((K#num#(num->P))->bool)->K#num#P->num) p = enc q ==> p = q`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`tr_tensor_diagonal_recut_capsule (Ks:K->bool) (Ps:P->bool) b`; `\x:K#num#(num->P). (:1)`;
      `tr_tensor_diagonal_recut_capsule_key:K#num#(num->P)->K`; `FST:K#num#P->K`;
      `\x:K#num#(num->P) u:1. tr_tensor_diagonal_recut_capsule_serialize x`]
      TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_PROFILE_EQ) THEN
    MAP_EVERY EXISTS_TAC
     [`RESTRICTION p (\x:K#num#(num->P). one)`; `RESTRICTION q (\x:K#num#(num->P). one)`] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_JOBSL_CAPSULE_FAITHFUL; tr_tensor_diagonal_jobs_choices;
      RESTRICTION_IN_CARTESIAN_PRODUCT; tr_tensor_diagonal_jobs_aggregate];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. Q p ==> tr_tensor_diagonal_multiset (X:K#num#P->bool)
                              ((enc:((K#num#(num->P))->bool)->K#num#P->num) p) /\
                            tr_tensor_diagonal_mcard (enc p) <= t`
  (LABEL_TAC "inM") THENL
   [X_GEN_TAC `p:(K#num#(num->P))->bool` THEN DISCH_TAC THEN
    USE_THEN "fp" (MP_TAC o C MATCH_MP (ASSUME `(Q:((K#num#(num->P))->bool)->bool) p`)) THEN
    USE_THEN "Q" (MP_TAC o C MATCH_MP (ASSUME `(Q:((K#num#(num->P))->bool)->bool) p`)) THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!x. x IN p ==> tr_tensor_diagonal_msupp (tr_tensor_diagonal_recut_capsule_serialize x)
                                 SUBSET (X:K#num#P->bool)` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN X_GEN_TAC `r:K#num#P` THEN DISCH_TAC THEN
      EXPAND_TAC "X" THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_JOBSL_SERIALIZE_SUPP) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `tr_tensor_diagonal_msupp ((enc:((K#num#(num->P))->bool)->K#num#P->num) p) SUBSET X`
    ASSUME_TAC THENL
     [EXPAND_TAC "enc" THEN REWRITE_TAC[SUBSET; tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN
      X_GEN_TAC `r:K#num#P` THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC NSUM_EQ_0 THEN REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; tr_tensor_diagonal_msupp; IN_ELIM_THM]) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_multiset; FINITE_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SOUPL_MCARD_SUPERSET] THEN
    EXPAND_TAC "enc" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN
    ASM_SMT_TAC[tr_tensor_diagonal_recut_capsule_volume; EQ_IMP_LE; NSUM_EQ;
      TR_TENSOR_DIAGONAL_RECUT_CAPSULE_SERIALIZE_CARD; TR_TENSOR_DIAGONAL_SOUPL_MCARD_SUPERSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (enc:((K#num#(num->P))->bool)->K#num#P->num) {p | Q p} SUBSET
                {m | tr_tensor_diagonal_multiset (X:K#num#P->bool) m /\ tr_tensor_diagonal_mcard m <= t}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SOUPL_MSET_BOUND; FINITE_IMAGE_INJ_EQ; FINITE_SUBSET;
    CARD_IMAGE_INJ; CARD_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Canonical presentation of bounded multisets.                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_contents = new_definition
 `tr_tensor_diagonal_recut_contents (Ix:I->bool) (v:I->A option) =
    \a. CARD {i | i IN Ix /\ v i = SOME a}`;;

let TR_TENSOR_DIAGONAL_JOBSL_OPTION_GET = prove
 (`!a:A. tr_tensor_diagonal_option_get (SOME a) = a`,
  ASM_SMT_TAC[tr_tensor_diagonal_option_get]);;

let TR_TENSOR_DIAGONAL_JOBSL_CONTENTS_TAB = prove
 (`!(Ix:I->bool) (v:I->A option).
     tr_tensor_diagonal_recut_contents Ix v =
     tr_tensor_diagonal_multiset_tab {i | i IN Ix /\ ~(v i = NONE)}
       (\i. tr_tensor_diagonal_option_get (v i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_recut_contents; tr_tensor_diagonal_multiset_tab] THEN
  X_GEN_TAC `a:A` THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:I` THEN
  STRUCT_CASES_TAC(ISPEC `(v:I->A option) i` (cases "option")) THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; TR_TENSOR_DIAGONAL_JOBSL_OPTION_GET] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_RECUT_MEM_CONTENTS = prove
 (`!(Ix:I->bool) (v:I->A option) a.
     FINITE Ix
     ==> (a IN tr_tensor_diagonal_msupp (tr_tensor_diagonal_recut_contents Ix v) <=> ?i. i IN Ix /\ v i = SOME a)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_JOBSL_CONTENTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_MEM_TAB;
    FINITE_RESTRICT; IN_ELIM_THM] THEN EQ_TAC THEN STRIP_TAC THEN EXISTS_TAC `i:I` THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  STRUCT_CASES_TAC(ISPEC `(v:I->A option) i` (cases "option")) THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; TR_TENSOR_DIAGONAL_JOBSL_OPTION_GET] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_RECUT_TOTAL_CONTENTS = prove
 (`!(Ix:I->bool) (v:I->A option) (f:A->C->int).
     FINITE Ix
     ==> tr_tensor_diagonal_jobs_total f (tr_tensor_diagonal_recut_contents Ix v) =
         (\c. isum Ix (\i. tr_tensor_diagonal_option_elim (&0) (\a. f a c) (v i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_jobs_total] THEN
  X_GEN_TAC `c:C` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_JOBSL_CONTENTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB; FINITE_RESTRICT] THEN
  REWRITE_TAC[ISUM_RESTRICT_SET] THEN MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(ISPEC `(v:I->A option) i` (cases "option")) THEN
  REWRITE_TAC[option_DISTINCT; tr_tensor_diagonal_option_elim; TR_TENSOR_DIAGONAL_JOBSL_OPTION_GET]);;

let TR_TENSOR_DIAGONAL_RECUT_PROD_CONTENTS = prove
 (`!(Ix:I->bool) (v:I->A option) f.
     FINITE Ix
     ==> tr_tensor_diagonal_miproduct (tr_tensor_diagonal_recut_contents Ix v) f =
         iproduct Ix (\i. tr_tensor_diagonal_option_elim (&1) f (v i))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_JOBSL_CONTENTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_PROD_TAB; FINITE_RESTRICT] THEN
  REWRITE_TAC[IPRODUCT_RESTRICT_SET] THEN MATCH_MP_TAC IPRODUCT_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(ISPEC `(v:I->A option) i` (cases "option")) THEN
  REWRITE_TAC[option_DISTINCT; tr_tensor_diagonal_option_elim; TR_TENSOR_DIAGONAL_JOBSL_OPTION_GET]);;

let TR_TENSOR_DIAGONAL_RECUT_SUM_EQ_OF_CONTENTS_EQ = prove
 (`!(Ix:I->bool) (v:I->A option) w (f:A option->int).
     FINITE Ix /\ tr_tensor_diagonal_recut_contents Ix v = tr_tensor_diagonal_recut_contents Ix w
     ==> isum Ix (\i. f (v i)) = isum Ix (\i. f (w i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!u:I->A option. isum Ix (\i. f (u i)) =
                  &(CARD (Ix:I->bool)) * f NONE +
                  tr_tensor_diagonal_jobs_total (\a (c:1). f (SOME a) - f NONE)
                    (tr_tensor_diagonal_recut_contents Ix u) one`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_TOTAL_CONTENTS; GSYM ISUM_CONST;
    GSYM ISUM_ADD] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(ISPEC `(u:I->A option) i` (cases "option")) THEN
  REWRITE_TAC[tr_tensor_diagonal_option_elim] THEN INT_ARITH_TAC);;

let tr_tensor_diagonal_linear_order = new_definition
 `tr_tensor_diagonal_linear_order (le:A->A->bool) <=>
    (!x. le x x) /\ (!x y. le x y /\ le y x ==> x = y) /\
    (!x y z. le x y /\ le y z ==> le x z) /\ (!x y. le x y \/ le y x)`;;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_REFINE_ORDER = prove
 (`!e:A->num. ?le. tr_tensor_diagonal_linear_order le /\ (!x y. e x < e y ==> le x y)`,
  GEN_TAC THEN
  X_CHOOSE_THEN `w:A->A->bool` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) (ISPEC `(:A)` WO) THEN
  ASM_REWRITE_TAC[woset; IN_UNIV] THEN STRIP_TAC THEN
  EXISTS_TAC `\x y:A. e x < e y \/ (e x = e y /\ w x y)` THEN
  ASM_SMT_TAC[tr_tensor_diagonal_linear_order]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_MONO_LE = prove
 (`!(le:A->A->bool) (e:A->num) D n (v:num->A).
     tr_tensor_diagonal_linear_order le /\ (!x y. e x < e y ==> le x y) /\
     (!x y. x IN D /\ y IN D /\ e x = e y ==> x = y) /\
     (!i. i < n ==> v i IN D) /\
     (!i j. i < n /\ j < n /\ i <= j ==> e (v i) <= e (v j))
     ==> !i j. i < n /\ j < n /\ i <= j ==> le (v i) (v j)`,
  ASM_SMT_TAC[tr_tensor_diagonal_linear_order]);;

let TR_TENSOR_DIAGONAL_HOST_SIMULATE_LE_REFINE = prove
 (`!(le:A->A->bool) (e:A->num) x y.
     tr_tensor_diagonal_linear_order le /\ (!x y. e x < e y ==> le x y) /\ le x y ==> e x <= e y`,
  ASM_SMT_TAC[tr_tensor_diagonal_linear_order]);;

let TR_TENSOR_DIAGONAL_JOBSL_CONTENTS_INJ_AUX = prove
 (`!(le:A option->A option->bool) n v w.
     tr_tensor_diagonal_linear_order le /\
     (!i j. i < n /\ j < n /\ i <= j ==> le (v i) (v j)) /\
     (!i j. i < n /\ j < n /\ i <= j ==> le (w i) (w j)) /\
     tr_tensor_diagonal_recut_contents {i | i < n} v = tr_tensor_diagonal_recut_contents {i | i < n} w
     ==> !i. i < n ==> le (w i) (v i)`,
  REWRITE_TAC[tr_tensor_diagonal_linear_order] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{j:num | j < n}`; `v:num->A option`; `w:num->A option`;
                 `\x:A option. if le x ((v:num->A option) i) then &0 else &1:int`]
    TR_TENSOR_DIAGONAL_RECUT_SUM_EQ_OF_CONTENTS_EQ) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC(INT_ARITH `!a b:int. a < b ==> ~(a = b)`) THEN
  MATCH_MP_TAC ISUM_LT THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_RECUT_CONTENTS_INJ = prove
 (`!(le:A option->A option->bool) n v w.
     tr_tensor_diagonal_linear_order le /\
     (!i j. i < n /\ j < n /\ i <= j ==> le (v i) (v j)) /\
     (!i j. i < n /\ j < n /\ i <= j ==> le (w i) (w j)) /\
     tr_tensor_diagonal_recut_contents {i | i < n} v = tr_tensor_diagonal_recut_contents {i | i < n} w
     ==> !i. i < n ==> v i = w i`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_JOBSL_CONTENTS_INJ_AUX; tr_tensor_diagonal_linear_order]);;

let TR_TENSOR_DIAGONAL_JOBSL_FINITE_MAX = prove
 (`!(le:B->B->bool) s.
     tr_tensor_diagonal_linear_order le /\ FINITE s /\ ~(s = {})
     ==> ?x. x IN s /\ !y. y IN s ==> le y x`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_linear_order] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_JOBSL_FINITE_LT = prove
 (`!n (P:num->bool). FINITE {i | i < n /\ P i}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_JOBSL_SORT = prove
 (`!(le:B->B->bool).
     tr_tensor_diagonal_linear_order le
     ==> !n M. FINITE (tr_tensor_diagonal_msupp M) /\ tr_tensor_diagonal_mcard M = n
               ==> ?v. EXTENSIONAL {i | i < n} v /\
                       (!i j. i < n /\ j < n /\ i <= j ==> le (v i) (v j)) /\
                       (!x. CARD {i | i < n /\ v i = x} = M x)`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [X_GEN_TAC `M:B->num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `M = (tr_tensor_diagonal_mempty:B->num)` SUBST1_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SOUPL_MCARD_EQ_0; tr_tensor_diagonal_multiset];
      ALL_TAC] THEN
    EXISTS_TAC `\i:num. (ARB:B)` THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL; LT; tr_tensor_diagonal_mempty; EMPTY_GSPEC;
      CARD_CLAUSES];
    ALL_TAC] THEN
  X_GEN_TAC `M:B->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(tr_tensor_diagonal_msupp (M:B->num) = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_mcard; NSUM_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`le:B->B->bool`; `tr_tensor_diagonal_msupp (M:B->num)`] TR_TENSOR_DIAGONAL_JOBSL_FINITE_MAX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`(:B)`; `M:B->num`; `x0:B`] TR_TENSOR_DIAGONAL_SOUPL_MCARD_SPLIT) THEN
  UNDISCH_TAC `(x0:B) IN tr_tensor_diagonal_msupp M` THEN
  REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_multiset; SUBSET_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "mc")))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\y. if y = x0 then (M:B->num) y - 1 else M y`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "mc" (K ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. if i < n then (w:num->B) i else if i = n then x0 else ARB` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `j < n` THENL
     [ASM_SIMP_TAC[ARITH_RULE `i <= j /\ j < n ==> i < n`]; ALL_TAC] THEN
    SUBGOAL_THEN `(j:num) = n` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LT_REFL] THEN
    ASM_CASES_TAC `i < n` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(w:num->B) i`) THEN
      ASM_SIMP_TAC[SUB_0; COND_ID; CARD_EQ_0; TR_TENSOR_DIAGONAL_JOBSL_FINITE_LT; EXTENSION;
        NOT_IN_EMPTY; IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[tr_tensor_diagonal_linear_order]];
    X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `x:B = x0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `{i | i < SUC n /\ (if i < n then (w:num->B) i else if i = n then x0 else ARB) = x0} =
                    n INSERT {i | i < n /\ w i = x0}` SUBST1_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      SIMP_TAC[CARD_CLAUSES; TR_TENSOR_DIAGONAL_JOBSL_FINITE_LT] THEN
      ASM_SMT_TAC[];
      SUBGOAL_THEN `{i | i < SUC n /\ (if i < n then (w:num->B) i else if i = n then x0 else ARB) = x} =
                    {i | i < n /\ w i = x}` SUBST1_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN
      ASM_REWRITE_TAC[]]]);;

let TR_TENSOR_DIAGONAL_RECUT_EXISTS_CONTENTS_EQ = prove
 (`!(le:A option->A option->bool) n m.
     tr_tensor_diagonal_linear_order le /\ tr_tensor_diagonal_multiset (:A) m /\ tr_tensor_diagonal_mcard m <= n
     ==> ?v. EXTENSIONAL {i | i < n} v /\
             (!i j. i < n /\ j < n /\ i <= j ==> le (v i) (v j)) /\
             tr_tensor_diagonal_recut_contents {i | i < n} v = m`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = \y:A option. tr_tensor_diagonal_option_elim (n - tr_tensor_diagonal_mcard (m:A->num)) m y` THEN
  SUBGOAL_THEN `tr_tensor_diagonal_msupp (M:A option->num) SUBSET
                NONE INSERT IMAGE SOME (tr_tensor_diagonal_msupp (m:A->num))` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[SUBSET; tr_tensor_diagonal_msupp; IN_ELIM_THM; IN_INSERT; IN_IMAGE] THEN
    X_GEN_TAC `y:A option` THEN
    STRUCT_CASES_TAC(ISPEC `y:A option` (cases "option")) THEN
    REWRITE_TAC[tr_tensor_diagonal_option_elim; option_INJ; option_DISTINCT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_msupp (m:A->num))` ASSUME_TAC THENL
   [ASM_MESON_TAC[tr_tensor_diagonal_multiset]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (NONE INSERT IMAGE SOME (tr_tensor_diagonal_msupp (m:A->num)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPEC `le:A option->A option->bool` TR_TENSOR_DIAGONAL_JOBSL_SORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`n:num`; `M:A option->num`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SOUPL_MCARD_SUPERSET; NSUM_CLAUSES; FINITE_IMAGE; IN_IMAGE;
      option_DISTINCT; NSUM_IMAGE; option_INJ] THEN
    EXPAND_TAC "M" THEN REWRITE_TAC[o_DEF; tr_tensor_diagonal_option_elim;
      GSYM tr_tensor_diagonal_mcard; ETA_AX] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->A option` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `v:num->A option` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_recut_contents; IN_ELIM_THM] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_option_elim]);;
