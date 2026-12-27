(* ========================================================================= *)
(* Labels for finite reads: a label comprises the original label (base) and  *)
(* shares (part) summing to its signal.                                      *)
(*                                                                           *)
(* Encoding. RH/rh_label_read.ml puts views on the shares, and views of      *)
(* Tensor/rh_price_view_defs.ml have idx-coded data. So the shares form a    *)
(* set of idx codes:                                                         *)
(*   rh_shares J g E x = the codes ixpair e (ixfun J p) with e in E, p i in  *)
(*   the carrier of g for i in J, and group_sum g J p = x e,                 *)
(* where J (a set of any type, FINITE in the theorems) indexes the shares,   *)
(* g is an abelian group whose elements are idx codes, E is the set of       *)
(* original labels and x:idx->idx the signal. Accessors: rh_shares_base z =  *)
(* ixfst z and rh_shares_part J z i = ixapp J (ixsnd z) i.                   *)
(*                                                                           *)
(* Theorems. RH_SHARES_EXT: codes agreeing in base and in the parts on J     *)
(* are equal. RH_SHARES_SUM_PART: the parts sum to the signal at the base.   *)
(* RH_SHARES_FINITE, RH_SHARES_NONEMPTY: the set of shares is finite, is     *)
(* not empty. RH_SHARES_BASE_SURJECTIVE is stated as an image equality       *)
(* (with J nonempty and x mapping E into the carrier of g).                  *)
(*                                                                           *)
(* The binders of the set comprehension in the definition of rh_shares are   *)
(* explicit (e, p): without them the comprehension would capture the         *)
(* parameter J.                                                              *)
(*                                                                           *)
(* Priority: prioritize_num.                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/grouptheory.ml";;
needs "Tensor/tr_basic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let rh_shares = new_definition
 `rh_shares (J:B->bool) (g:idx group) (E:idx->bool) (x:idx->idx) =
        {ixpair e (ixfun J (p:B->idx)) | e,p | e IN E /\
                                (!i. i IN J ==> p i IN group_carrier g) /\
                                group_sum g J p = x e}`;;

let rh_shares_base = new_definition
 `rh_shares_base (z:idx) = ixfst z`;;

let rh_shares_part = new_definition
 `rh_shares_part (J:B->bool) (z:idx) (i:B) = ixapp J (ixsnd z) i`;;

let RH_SHARES_PART_ETA = prove
 (`!(J:B->bool) z. rh_shares_part J z = ixapp J (ixsnd z)`,
  REWRITE_TAC[FUN_EQ_THM; rh_shares_part]);;

let RH_SHARES_IN = prove
 (`!(J:B->bool) (g:idx group) E x z.
        FINITE J
        ==> (z IN rh_shares J g E x <=>
             rh_shares_base z IN E /\
             (!i. i IN J ==> rh_shares_part J z i IN group_carrier g) /\
             group_sum g J (rh_shares_part J z) = x (rh_shares_base z) /\
             z = ixpair (rh_shares_base z) (ixfun J (rh_shares_part J z)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_shares; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `e:idx` (X_CHOOSE_THEN `p:B->idx`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[rh_shares_base; RH_SHARES_PART_ETA; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ; GROUP_SUM_EQ];
    ASM_SMT_TAC[]]);;

let RH_SHARES_SUM_PART = prove
 (`!(J:B->bool) (g:idx group) E x z.
        FINITE J /\ z IN rh_shares J g E x
        ==> group_sum g J (rh_shares_part J z) = x (rh_shares_base z)`,
  SMT_TAC[RH_SHARES_IN]);;

let RH_SHARES_EXT = prove
 (`!(J:B->bool) (g:idx group) E x z z'.
        FINITE J /\ z IN rh_shares J g E x /\ z' IN rh_shares J g E x /\
        rh_shares_base z = rh_shares_base z' /\
        (!i. i IN J ==> rh_shares_part J z i = rh_shares_part J z' i)
        ==> z = z'`,
  ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; RH_SHARES_IN]);;

let RH_SHARES_FINITE = prove
 (`!(J:B->bool) (g:idx group) E x.
        FINITE J /\ FINITE E /\ FINITE (group_carrier g)
        ==> FINITE (rh_shares J g E x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `ixprod E (ixpi (J:B->bool) (\i. group_carrier (g:idx group)))` THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXPI; SUBSET; rh_shares;
    IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI]);;

let RH_SHARES_BASE_SURJECTIVE = prove
 (`!(J:B->bool) (g:idx group) E x.
        abelian_group g /\ FINITE J /\ ~(J = {}) /\
        (!e. e IN E ==> x e IN group_carrier g)
        ==> IMAGE rh_shares_base (rh_shares J g E x) = E`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `e:idx` THEN REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
   [ASM_SMT_TAC[RH_SHARES_IN]; DISCH_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `i0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  EXISTS_TAC `ixpair e (ixfun (J:B->bool)
                 (\i. if i = i0 then (x:idx->idx) e else group_id g))` THEN
  REWRITE_TAC[rh_shares_base; TR_BASIC_IXPAIR; rh_shares; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`e:idx`; `\i:B. if i = i0 then (x:idx->idx) e else group_id g`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum g {i0:B} (\i. if i = i0 then (x:idx->idx) e else group_id g)` THEN
  ASM_SMT_TAC[GROUP_SUM_SUPERSET; SING_SUBSET; GROUP_SUM_SING]);;

let RH_SHARES_NONEMPTY = prove
 (`!(J:B->bool) (g:idx group) E x.
        abelian_group g /\ FINITE J /\ ~(J = {}) /\ ~(E = {}) /\
        (!e. e IN E ==> x e IN group_carrier g)
        ==> ~(rh_shares J g E x = {})`,
  ASM_SMT_TAC[RH_SHARES_BASE_SURJECTIVE; IMAGE_CLAUSES]);;
