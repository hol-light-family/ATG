(* ========================================================================= *)
(* Integer linear combinations of a family P(0), ..., P(r-1) of elements of  *)
(* a group, and independence of the family (no nontrivial integer relation): *)
(* in an abelian group no nontrivial combination of an independent family    *)
(* has finite order.                                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 32 theorems of this file are kept.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/mwheight.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_posdef_iface = !the_interface;;
let ellport_posdef_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Integer linear combinations P(0)^c(0) * ... * P(r-1)^c(r-1) in a group.   *)
(* ------------------------------------------------------------------------- *)

let group_lincomb = define
 `(group_lincomb (G:A group) (P:num->A) (c:num->int) 0 = group_id G) /\
  (group_lincomb G P c (SUC r) =
        group_mul G (group_lincomb G P c r) (group_zpow G (P r) (c r)))`;;

let GROUP_LINCOMB = prove
 (`!G (P:num->A) c r.
        (!i. i < r ==> P i IN group_carrier G)
        ==> group_lincomb G P c r IN group_carrier G`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[group_lincomb; GROUP_ID; GROUP_MUL; GROUP_ZPOW]);;

let GROUP_LINCOMB_ADD = prove
 (`!G (P:num->A) c d r.
        abelian_group G /\ (!i. i < r ==> P i IN group_carrier G)
        ==> group_mul G (group_lincomb G P c r) (group_lincomb G P d r) =
            group_lincomb G P (\i. c i + d i) r`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_lincomb] THENL
   [SIMP_TAC[GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < r ==> (P:num->A) i IN group_carrier G` ASSUME_TAC
  THENL [ASM_MESON_TAC[ARITH_RULE `(i:num) < r ==> i < SUC r`]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(P:num->A) r IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `(r:num) < SUC r`]; ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_ZPOW_ADD; ABELIAN_GROUP_MUL_MUL_SWAP; GROUP_LINCOMB;
    GROUP_ZPOW]);;

let GROUP_LINCOMB_ZPOW = prove
 (`!G (P:num->A) c z r.
        abelian_group G /\ (!i. i < r ==> P i IN group_carrier G)
        ==> group_zpow G (group_lincomb G P c r) z =
            group_lincomb G P (\i. z * c i) r`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_lincomb; GROUP_ZPOW_ID] THEN
  ASM_SMT_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_LINCOMB; GROUP_ZPOW;
    GROUP_ZPOW_MUL]);;

let GROUP_LINCOMB_POW = prove
 (`!G (P:num->A) c n r.
        abelian_group G /\ (!i. i < r ==> P i IN group_carrier G)
        ==> group_pow G (group_lincomb G P c r) n =
            group_lincomb G P (\i. &n * c i) r`,
  SIMP_TAC[GSYM GROUP_LINCOMB_ZPOW; GROUP_ZPOW_POW]);;

(* In an abelian group a combination is the finite group_sum                 *)
(* (Library/grouptheory.ml) over the index set {i | i < r}.                  *)

let GROUP_LINCOMB_GROUP_SUM = prove
 (`!G (P:num->A) c r.
        abelian_group G /\ (!i. i < r ==> P i IN group_carrier G)
        ==> group_lincomb G P c r =
            group_sum G {i | i < r} (\i. group_zpow G (P i) (c i))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_lincomb] THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; GROUP_SUM_CLAUSES_EXISTS]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < r ==> (P:num->A) i IN group_carrier G` ASSUME_TAC
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `{i | i < SUC r} = r INSERT {i:num | i < r}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
    rand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; IN_ELIM_THM;
               LT_REFL] THEN
  ASM_SMT_TAC[abelian_group; GROUP_ZPOW; GROUP_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Independence of a family P(0), ..., P(r-1): no nontrivial integer         *)
(* relation. In an abelian group no nontrivial combination is then even of   *)
(* finite order.                                                             *)
(* ------------------------------------------------------------------------- *)

let group_independent = new_definition
 `group_independent (G:A group) (P:num->A) r <=>
        (!i. i < r ==> P i IN group_carrier G) /\
        !c. group_lincomb G P c r = group_id G ==> !i. i < r ==> c i = &0`;;

let GROUP_INDEPENDENT_TORSION = prove
 (`!G (P:num->A) r c n.
        abelian_group G /\ group_independent G P r /\ ~(n = 0) /\
        group_pow G (group_lincomb G P c r) n = group_id G
        ==> !i. i < r ==> c i = &0`,
  ASM_SMT_TAC[group_independent; GROUP_LINCOMB_POW; INT_ENTIRE]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_posdef_iface;;
type_invention_error := ellport_posdef_tie;;
