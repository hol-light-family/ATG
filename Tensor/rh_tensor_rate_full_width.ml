(* ========================================================================= *)
(* Prices of full width. The exponential price rho p induces a monotone      *)
(* multiplicative map on tensor classes (rh_tensor_rate_full_value:          *)
(* RH_TENSOR_RATE_FULL_VALUE_MONOID, RH_TENSOR_RATE_FULL_MONO); when the     *)
(* width of all sites is 1 it is additive (a sandwich between n+1 times:     *)
(* RH_TENSOR_RATE_FULL_SANDWICH, RH_TENSOR_RATE_FULL_ADD), hence rho p is a  *)
(* spectral point (RH_TENSOR_RATE_FULL_IS_POINT); logarithms and scaling     *)
(* of rho (RH_TENSOR_RATE_FULL_LOG, _FULL_SCALE);                            *)
(* collapsed prices vanish (_FULL_COLLAPSED); normalized prices              *)
(* (rh_tensor_rate_full_normalized); every price is scaled on finite site    *)
(* sets (_FULL_SCALED), hence a rate system (_FULL_RATES); the soft max law  *)
(* for readable direct sums (_FULL_SOFT, _FULL_DIRECT).                      *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_rank.ml,                                  *)
(* Tensor/tr_schanuel_tensor_price_basic.ml).                                *)
(* - A price is p with tr_schanuel_tensor_price_is_price k p (a price on     *)
(*   the sites S; the theorems for a finite site set s speak of the objects  *)
(*   of s, rh_tensor_rate_objs k s). The width of all sites is               *)
(*   tr_schanuel_tensor_price_price_width k p s (\a. a); rho p is            *)
(*   tr_schanuel_tensor_price_price_rho k p; the scaled price and the        *)
(*   pullback are tr_schanuel_tensor_price_price_scale k p r and             *)
(*   tr_schanuel_tensor_price_price_pull k p f.                              *)
(* - rh_tensor_rate_full_value k s p c is chosen through a representative    *)
(*   of the class c; it is meaningful on the classes                         *)
(*   (RH_TENSOR_RATE_FULL_VALUE_TENSOR_CLASS).                               *)
(* - rh_tensor_rate_full_normalized k s p is the price scaled by the inverse *)
(*   width (that the width is positive is a hypothesis of the lemmas).       *)
(* - RH_TENSOR_RATE_FULL_DIRECT: the sites are g:B->S on a finite index set  *)
(*   Is of any type; their set is IMAGE g Is.                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 47 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_rank.ml";;
needs "Library/binomial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The value map on classes.                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_tensor_rate_full_value = new_definition
 `rh_tensor_rate_full_value (k:A ring) (s:S->bool) (p:(S)layout#(idx->A)->real) c =
    @r. ?x. x IN rh_tensor_rate_objs k s /\ c = rh_tensor_rate_tensor_class k s x /\
            r = tr_schanuel_tensor_price_price_rho k p x`;;

let RH_TENSOR_RATE_SEMIRING_AD_LCOMM = prove
 (`!C z u ad mu (a:B) b w.
        rh_tensor_rate_comm_semiring C z u ad mu /\ a IN C /\ b IN C /\ w IN C
        ==> ad a (ad b w) = ad b (ad a w)`,
  ASM_SMT_TAC[rh_tensor_rate_comm_semiring]);;

let RH_TENSOR_RATE_SEMIRING_ITLIST_MOVE = prove
 (`!C z u ad mu (f:A->B) h q.
        rh_tensor_rate_comm_semiring C z u ad mu /\ f h IN C /\
        (!j. MEM j q ==> f j IN C)
        ==> !p. (!j. MEM j p ==> f j IN C)
                ==> ITLIST (\j a. ad (f j) a) (APPEND p (CONS h q)) z =
                    ad (f h) (ITLIST (\j a. ad (f j) a) (APPEND p q) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; ITLIST; MEM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `ITLIST (\j a. (ad:B->B->B) ((f:A->B) j) a) (APPEND t q) z IN C` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o ISPECL [`f:A->B`] o
      MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TENSOR_RATE_SEMIRING_ITLIST_IN)) THEN
    ASM_SMT_TAC[MEM_APPEND];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_SEMIRING_AD_LCOMM]);;

let RH_TENSOR_RATE_DISTINCT_INSERT = prove
 (`!(h:A) l. CARD (h INSERT set_of_list l) = SUC (LENGTH l)
             ==> ~MEM h l /\ CARD (set_of_list l) = LENGTH l`,
  ASM_SMT_TAC[CARD_SET_OF_LIST_LE; IN_SET_OF_LIST; CARD_CLAUSES; FINITE_SET_OF_LIST]);;

let RH_TENSOR_RATE_SEMIRING_ITLIST_PERM = prove
 (`!C z u ad mu (f:A->B).
        rh_tensor_rate_comm_semiring C z u ad mu
        ==> !l1 l2. CARD (set_of_list l1) = LENGTH l1 /\
                    CARD (set_of_list l2) = LENGTH l2 /\
                    set_of_list l1 = set_of_list l2 /\ (!j. MEM j l1 ==> f j IN C)
                    ==> ITLIST (\j a. ad (f j) a) l1 z = ITLIST (\j a. ad (f j) a) l2 z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THENL
   [ASM_SMT_TAC[SET_OF_LIST_EQ_EMPTY]; ALL_TAC] THEN
  X_GEN_TAC `l2:A list` THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (h:A) l2` MP_TAC THENL
   [ASM_SMT_TAC[IN_SET_OF_LIST; set_of_list]; ALL_TAC] THEN
  REWRITE_TAC[MEM_APPEND_DECOMPOSE] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A list` (X_CHOOSE_THEN `q:A list` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[set_of_list; SET_OF_LIST_APPEND; LENGTH; LENGTH_APPEND; MEM;
                              MEM_APPEND]) THEN
  SUBGOAL_THEN `~MEM (h:A) (APPEND p q) /\
                CARD (set_of_list (APPEND p q)) = LENGTH (APPEND p q)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC RH_TENSOR_RATE_DISTINCT_INSERT THEN
    REWRITE_TAC[SET_OF_LIST_APPEND; LENGTH_APPEND] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq (concl th) &&
      can (find_term ((=) `CARD:(A->bool)->num`)) (concl th) &&
      can (find_term ((=) `q:A list`)) (concl th))) THEN
    MATCH_MP_TAC(ARITH_RULE `(a:num) = c /\ (b:num) = d ==> a = b ==> c = d`) THEN
    CONJ_TAC THENL [AP_TERM_TAC THEN SET_TAC[]; ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`f:A->B`; `h:A`; `q:A list`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TENSOR_RATE_SEMIRING_ITLIST_MOVE)) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_SET_OF_LIST]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p:A list`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_SET_OF_LIST]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ITLIST] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[IN_SET_OF_LIST; SET_OF_LIST_APPEND; RH_TENSOR_RATE_DISTINCT_INSERT]);;

let RH_TENSOR_RATE_SEMIRING_AXIOMS = prove
 (`!C z u ad mu.
        rh_tensor_rate_comm_semiring C z u ad mu
        ==> (z:B) IN C /\ u IN C /\
            (!x y. x IN C /\ y IN C ==> ad x y IN C /\ mu x y IN C) /\
            (!x y. x IN C /\ y IN C ==> ad x y = ad y x /\ mu x y = mu y x) /\
            (!x y w. x IN C /\ y IN C /\ w IN C
                     ==> ad x (ad y w) = ad (ad x y) w /\ mu x (mu y w) = mu (mu x y) w /\
                         mu x (ad y w) = ad (mu x y) (mu x w)) /\
            (!x. x IN C ==> ad z x = x /\ mu u x = x /\ mu z x = z) /\
            (!x. x IN C ==> ad x z = x /\ mu x u = x /\ mu x z = z) /\
            (!x y w. x IN C /\ y IN C /\ w IN C
                     ==> mu (ad x y) w = ad (mu x w) (mu y w))`,
  ASM_SMT_TAC[rh_tensor_rate_comm_semiring]);;

let RH_TENSOR_RATE_SEMIRING_AD_SWAP4 = prove
 (`!C z u ad mu (a:B) b c d.
        rh_tensor_rate_comm_semiring C z u ad mu /\ a IN C /\ b IN C /\ c IN C /\ d IN C
        ==> ad (ad a b) (ad c d) = ad (ad a c) (ad b d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS (MATCH_MP RH_TENSOR_RATE_SEMIRING_AXIOMS th) in
    let cl = el 2 cs and asc = el 4 cs in
    MP_TAC(SPECL [`c:B`;`d:B`] cl) THEN MP_TAC(SPECL [`b:B`;`d:B`] cl) THEN
    MP_TAC(SPECL [`a:B`;`b:B`;`(ad:B->B->B) c d`] asc) THEN
    MP_TAC(SPECL [`a:B`;`c:B`;`(ad:B->B->B) b d`] asc)) THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_SEMIRING_AD_LCOMM]);;

let RH_TENSOR_RATE_SEMIRING_SUM_CLAUSES = prove
 (`!C z u ad mu (f:A->B).
        rh_tensor_rate_comm_semiring C z u ad mu
        ==> rh_tensor_rate_semiring_sum z ad {} f = z /\
            !a J. FINITE J /\ ~(a IN J) /\ f a IN C /\ (!j. j IN J ==> f j IN C)
                  ==> rh_tensor_rate_semiring_sum z ad (a INSERT J) f =
                      ad (f a) (rh_tensor_rate_semiring_sum z ad J f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[rh_tensor_rate_semiring_sum; LIST_OF_SET_EMPTY; ITLIST] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(ad:B->B->B) ((f:A->B) a) (ITLIST (\j b. ad (f j) b) (list_of_set J) z) =
    ITLIST (\j b. ad (f j) b) (CONS a (list_of_set J)) z`
  SUBST1_TAC THENL [REWRITE_TAC[ITLIST]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_SEMIRING_ITLIST_PERM) THEN
  ASM_SMT_TAC[LIST_OF_SET_PROPERTIES; FINITE_INSERT; set_of_list; LENGTH; CARD_CLAUSES;
    MEM_LIST_OF_SET]);;

let RH_TENSOR_RATE_SEMIRING_SUM_IN = prove
 (`!C z u ad mu (f:A->B) J.
        rh_tensor_rate_comm_semiring C z u ad mu /\ FINITE J /\
        (!j. j IN J ==> f j IN C)
        ==> rh_tensor_rate_semiring_sum z ad J f IN C`,
  ASM_SMT_TAC[rh_tensor_rate_semiring_sum; RH_TENSOR_RATE_SEMIRING_ITLIST_IN; MEM_LIST_OF_SET]);;

let RH_TENSOR_RATE_SEMIRING_SUM_ADD = prove
 (`!C z u ad mu (f:A->B) g J.
        rh_tensor_rate_comm_semiring C z u ad mu /\ FINITE J /\
        (!j. j IN J ==> f j IN C /\ g j IN C)
        ==> rh_tensor_rate_semiring_sum z ad J (\j. ad (f j) (g j)) =
            ad (rh_tensor_rate_semiring_sum z ad J f) (rh_tensor_rate_semiring_sum z ad J g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> let cs = CONJUNCTS (MATCH_MP RH_TENSOR_RATE_SEMIRING_AXIOMS th) in
    MAP_EVERY (fun i -> ASSUME_TAC (el i cs)) [0;1;2;5;6]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `f:A->B` o MATCH_MP RH_TENSOR_RATE_SEMIRING_SUM_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `g:A->B` o MATCH_MP RH_TENSOR_RATE_SEMIRING_SUM_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `\j. (ad:B->B->B) ((f:A->B) j) (g j)` o
    MATCH_MP RH_TENSOR_RATE_SEMIRING_SUM_CLAUSES) THEN
  SPEC_TAC(`J:A->bool`,`J:A->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_SEMIRING_AD_SWAP4;
    RH_TENSOR_RATE_SEMIRING_SUM_IN]);;

let RH_TENSOR_RATE_SEMIRING_SUM_RMUL = prove
 (`!C z u ad mu (f:A->B) c J.
        rh_tensor_rate_comm_semiring C z u ad mu /\ c IN C /\ FINITE J /\
        (!j. j IN J ==> f j IN C)
        ==> mu (rh_tensor_rate_semiring_sum z ad J f) c =
            rh_tensor_rate_semiring_sum z ad J (\j. mu (f j) c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> let cs = CONJUNCTS (MATCH_MP RH_TENSOR_RATE_SEMIRING_AXIOMS th) in
    MAP_EVERY (fun i -> ASSUME_TAC (el i cs)) [0;1;2;5;6]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `f:A->B` o MATCH_MP RH_TENSOR_RATE_SEMIRING_SUM_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `\j. (mu:B->B->B) ((f:A->B) j) c` o
    MATCH_MP RH_TENSOR_RATE_SEMIRING_SUM_CLAUSES) THEN
  DISCH_TAC THEN SPEC_TAC(`J:A->bool`,`J:A->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `J:A->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[RH_TENSOR_RATE_SEMIRING_SUM_IN;
    RH_TENSOR_RATE_SEMIRING_AXIOMS]);;

let RH_TENSOR_RATE_SEMIRING_SUM_NUMSEG_TOP = prove
 (`!C z u ad mu (f:num->B) n.
        rh_tensor_rate_comm_semiring C z u ad mu /\ (!i. i <= SUC n ==> f i IN C)
        ==> rh_tensor_rate_semiring_sum z ad (0..SUC n) f =
            ad (f (SUC n)) (rh_tensor_rate_semiring_sum z ad (0..n) f)`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[NUMSEG_CLAUSES; RH_TENSOR_RATE_SEMIRING_SUM_CLAUSES;
    FINITE_NUMSEG; IN_NUMSEG]);;

let RH_TENSOR_RATE_SEMIRING_SUM_NUMSEG_0 = prove
 (`!C z u ad mu (f:num->B).
        rh_tensor_rate_comm_semiring C z u ad mu /\ f 0 IN C
        ==> rh_tensor_rate_semiring_sum z ad (0..0) f = f 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NUMSEG_SING] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o ISPEC `f:num->B` o MATCH_MP RH_TENSOR_RATE_SEMIRING_SUM_CLAUSES) THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_SEMIRING_AXIOMS; FINITE_EMPTY]);;

let RH_TENSOR_RATE_SEMIRING_SUM_NUMSEG_BOT = prove
 (`!C z u ad mu (f:num->B).
        rh_tensor_rate_comm_semiring C z u ad mu
        ==> !n. (!i. i <= SUC n ==> f i IN C)
                ==> rh_tensor_rate_semiring_sum z ad (0..SUC n) f =
                    ad (f 0) (rh_tensor_rate_semiring_sum z ad (0..n) (\i. f (SUC i)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun sem ->
    let law th = MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] th) sem in
    INDUCT_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[law RH_TENSOR_RATE_SEMIRING_SUM_NUMSEG_TOP; LE_REFL; LE_SUC;
                 law RH_TENSOR_RATE_SEMIRING_SUM_NUMSEG_0;
                 ARITH_RULE `i <= n ==> i <= SUC n`] THENL
     [ASM_MESON_TAC[MATCH_MP RH_TENSOR_RATE_SEMIRING_AXIOMS sem; LE_0; LE_REFL];
      ASM_SMT_TAC[RH_TENSOR_RATE_SEMIRING_AD_LCOMM; RH_TENSOR_RATE_SEMIRING_SUM_IN; FINITE_NUMSEG;
        IN_NUMSEG; LE_SUC]]));;

let RH_TENSOR_RATE_SEMIRING_NAT_FACTS = prove
 (`!(C:B->bool) (z:B) (u:B) (ad:B->B->B) (mu:B->B->B).
        rh_tensor_rate_comm_semiring C z u ad mu
        ==> (!n. rh_tensor_rate_semiring_nat z u ad n IN C) /\
            rh_tensor_rate_semiring_nat z u ad 0 = z /\
            rh_tensor_rate_semiring_nat z u ad 1 = u /\
            (!m n. rh_tensor_rate_semiring_nat z u ad (m + n) =
                   ad (rh_tensor_rate_semiring_nat z u ad m)
                      (rh_tensor_rate_semiring_nat z u ad n)) /\
            (!x n. x IN C ==> rh_tensor_rate_semiring_pow u mu x n IN C)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> let cs = CONJUNCTS (MATCH_MP RH_TENSOR_RATE_SEMIRING_AXIOMS th) in
    MAP_EVERY (fun i -> ASSUME_TAC (el i cs)) [0;1;2;4;5;6]) THEN
  SUBGOAL_THEN `!n. rh_tensor_rate_semiring_nat (z:B) u ad n IN C` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_tensor_rate_semiring_nat; RH_TENSOR_RATE_SEMIRING_NSMUL_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_tensor_rate_semiring_nat (z:B) u ad 0 = z` ASSUME_TAC THENL
   [REWRITE_TAC[rh_tensor_rate_semiring_nat; rh_tensor_rate_semiring_nsmul]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. rh_tensor_rate_semiring_nat (z:B) u ad (SUC n) =
                    ad (rh_tensor_rate_semiring_nat z u ad n) u` ASSUME_TAC THENL
   [REWRITE_TAC[rh_tensor_rate_semiring_nat; rh_tensor_rate_semiring_nsmul]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[num_CONV `1`];
    GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[ADD_CLAUSES];
    GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    INDUCT_TAC THEN ASM_SIMP_TAC[rh_tensor_rate_semiring_pow]]);;

let RH_TENSOR_RATE_SEMIRING_LAWS = prove
 (`!C z u ad mu (a:B) b c.
        rh_tensor_rate_comm_semiring C z u ad mu /\ a IN C /\ b IN C /\ c IN C
        ==> mu a (mu b c) = mu (mu a b) c /\ mu a (ad b c) = ad (mu a b) (mu a c) /\
            mu a b = mu b a /\ ad a b = ad b a /\ ad a (ad b c) = ad (ad a b) c`,
  ASM_SMT_TAC[RH_TENSOR_RATE_SEMIRING_AXIOMS]);;

let RH_TENSOR_RATE_SEMIRING_MU_RCOMM = prove
 (`!C z u ad mu (a:B) b c.
        rh_tensor_rate_comm_semiring C z u ad mu /\ a IN C /\ b IN C /\ c IN C
        ==> mu (mu a b) c = mu (mu a c) b`,
  MESON_TAC[RH_TENSOR_RATE_SEMIRING_LAWS]);;

let RH_TENSOR_RATE_SEMIRING_MU_ASSOC2 = prove
 (`!C z u ad mu (a:B) b c d.
        rh_tensor_rate_comm_semiring C z u ad mu /\ a IN C /\ b IN C /\ c IN C /\ d IN C
        ==> mu (mu a (mu b c)) d = mu a (mu b (mu c d))`,
  ASM_SMT_TAC[rh_tensor_rate_comm_semiring]);;

let RH_TENSOR_RATE_SEMIRING_MU_INSERT = prove
 (`!C z u ad mu (a:B) b c d.
        rh_tensor_rate_comm_semiring C z u ad mu /\ a IN C /\ b IN C /\ c IN C /\ d IN C
        ==> mu (mu a (mu b c)) d = mu a (mu (mu b d) c)`,
  ASM_SMT_TAC[rh_tensor_rate_comm_semiring; RH_TENSOR_RATE_SEMIRING_MU_RCOMM]);;

let RH_TENSOR_RATE_SEMIRING_BINOMIAL_GEN = prove
 (`!(C:B->bool) z u ad mu (NN:num->B) (PP:B->num->B) x y.
        rh_tensor_rate_comm_semiring C z u ad mu /\ x IN C /\ y IN C /\
        (!n. NN n IN C) /\ NN 0 = z /\ NN 1 = u /\ (!m n. NN (m + n) = ad (NN m) (NN n)) /\
        (!w n. w IN C ==> PP w n IN C) /\ (!w. PP w 0 = u) /\
        (!w n. PP w (SUC n) = mu (PP w n) w)
        ==> !n. PP (ad x y) n =
                rh_tensor_rate_semiring_sum z ad (0..n)
                  (\i. mu (NN (binom(n,i))) (mu (PP x i) (PP y (n - i))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> let cs = CONJUNCTS (MATCH_MP RH_TENSOR_RATE_SEMIRING_AXIOMS th) in
    MAP_EVERY (fun i -> ASSUME_TAC (el i cs)) [0;1;2;5;6;7]) THEN
  SUBGOAL_THEN `(!i. (PP:B->num->B) x i IN C) /\ (!i. (PP:B->num->B) y i IN C) /\
                (!i. (mu:B->B->B) ((PP:B->num->B) x i) x IN C) /\
                (!i j. (mu:B->B->B) ((PP:B->num->B) x i) (PP y j) IN C) /\
                (!i j. (mu:B->B->B) (mu ((PP:B->num->B) x i) x) (PP y j) IN C)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:B. a IN C ==> (mu:B->B->B) a (ad (x:B) (y:B)) = ad (mu a x) (mu a y)`
  ASSUME_TAC THENL [ASM_MESON_TAC[RH_TENSOR_RATE_SEMIRING_LAWS]; ALL_TAC] THEN
  SUBGOAL_THEN `!n i. binom(SUC n,i) = (if i = 0 then 0 else binom(n,i - 1)) + binom(n,i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[binom; NOT_SUC; SUC_SUB1] THEN ARITH_TAC;
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[RH_TENSOR_RATE_SEMIRING_SUM_NUMSEG_0; binom; SUB_REFL]; ALL_TAC] THEN
  FIRST_ASSUM(fun sem ->
    let law th = MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] th) sem in
    ASM_SIMP_TAC[law RH_TENSOR_RATE_SEMIRING_SUM_ADD; FINITE_NUMSEG] THEN BINOP_TAC THEN
    ASM_SIMP_TAC[law RH_TENSOR_RATE_SEMIRING_SUM_RMUL; FINITE_NUMSEG] THENL
     [ASM_SIMP_TAC[law RH_TENSOR_RATE_SEMIRING_MU_INSERT; RH_TENSOR_RATE_SEMIRING_SUM_IN;
                   law RH_TENSOR_RATE_SEMIRING_SUM_NUMSEG_BOT; FINITE_NUMSEG;
                   NOT_SUC; SUC_SUB1; SUB_SUC];
      ASM_SIMP_TAC[law RH_TENSOR_RATE_SEMIRING_MU_ASSOC2; RH_TENSOR_RATE_SEMIRING_SUM_IN;
                   law RH_TENSOR_RATE_SEMIRING_SUM_NUMSEG_TOP; FINITE_NUMSEG;
                   BINOM_LT; LT]]) THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_SEMIRING_SUM_EQ; FINITE_NUMSEG; IN_NUMSEG]);;

let RH_TENSOR_RATE_SEMIRING_SUM_IMAGE = prove
 (`!C z u ad mu (e:A->D) (f:D->B) J.
        rh_tensor_rate_comm_semiring C z u ad mu /\ FINITE J /\
        (!x y. x IN J /\ y IN J /\ e x = e y ==> x = y) /\ (!j. j IN J ==> f (e j) IN C)
        ==> rh_tensor_rate_semiring_sum z ad (IMAGE e J) f =
            rh_tensor_rate_semiring_sum z ad J (\j. f (e j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o ISPEC `f:D->B` o MATCH_MP RH_TENSOR_RATE_SEMIRING_SUM_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o ISPEC `\j. (f:D->B) ((e:A->D) j)` o
    MATCH_MP RH_TENSOR_RATE_SEMIRING_SUM_CLAUSES) THEN
  SPEC_TAC(`J:A->bool`,`J:A->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[IMAGE_CLAUSES; IN_IMAGE; FINITE_IMAGE]);;

let RH_TENSOR_RATE_FULL_LE_SUM = prove
 (`!(k:A ring) (s:S->bool) (J:B->bool) c j.
        field k /\ FINITE s /\ ~(s = {}) /\ FINITE J /\ j IN J /\
        (!i. i IN J ==> c i IN rh_tensor_rate_tensor_classes k s)
        ==> rh_tensor_rate_tensor_class_le k s (c j) (rh_tensor_rate_tensor_class_sum k s J c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[rh_tensor_rate_tensor_class_sum] THEN
  MP_TAC(ISPECL [`rh_tensor_rate_tensor_classes (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_zero (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_one (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_add (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_mul (k:A ring) (s:S->bool)`;
                 `c:B->(S)layout#(idx->A)->bool`] RH_TENSOR_RATE_SEMIRING_SUM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`j:B`; `J DELETE (j:B)`] o CONJUNCT2) THEN
  ASM_SMT_TAC[FINITE_DELETE; INSERT_DELETE; RH_TENSOR_RATE_SEMIRING_SUM_IN;
    RH_TENSOR_RATE_TENSOR_CLASS_ADD_LE_ADD; RH_TENSOR_RATE_TENSOR_CLASS_NONNEG;
    rh_tensor_rate_comm_semiring]);;

let RH_TENSOR_RATE_FULL_VALUE_TENSOR_CLASS = prove
 (`!(k:A ring) (s:S->bool) p x.
        tr_schanuel_tensor_price_is_price k p /\ x IN rh_tensor_rate_objs k s
        ==> rh_tensor_rate_full_value k s p (rh_tensor_rate_tensor_class k s x) =
            tr_schanuel_tensor_price_price_rho k p x`,
  ASM_SMT_TAC[rh_tensor_rate_full_value; RH_TENSOR_RATE_TENSOR_CLASS_EQ;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_RES; RH_TENSOR_RATE_OBJS_OBJ]);;

let RH_TENSOR_RATE_FULL_VALUE_MONOID = prove
 (`!(k:A ring) (s:S->bool) p.
        tr_schanuel_tensor_price_is_price k p
        ==> rh_tensor_rate_full_value k s p (rh_tensor_rate_tensor_class_one k s) = &1 /\
            rh_tensor_rate_full_value k s p (rh_tensor_rate_tensor_class_zero k s) = &0 /\
            !c d. c IN rh_tensor_rate_tensor_classes k s /\
                  d IN rh_tensor_rate_tensor_classes k s
                  ==> rh_tensor_rate_full_value k s p (rh_tensor_rate_tensor_class_mul k s c d) =
                      rh_tensor_rate_full_value k s p c * rh_tensor_rate_full_value k s p d`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD;
    RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_ONE; RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_ZERO;
    RH_TENSOR_RATE_FULL_VALUE_TENSOR_CLASS; RH_TENSOR_RATE_OBJS_CLAUSES;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ONE; TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ZERO;
    RH_TENSOR_RATE_TENSOR_CLASS_ONTO; RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_MUL;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_MUL; RH_TENSOR_RATE_OBJS_OBJ]);;

let RH_TENSOR_RATE_FULL_MONO = prove
 (`!(k:A ring) (s:S->bool) p c d.
        tr_schanuel_tensor_price_is_price k p /\
        c IN rh_tensor_rate_tensor_classes k s /\ d IN rh_tensor_rate_tensor_classes k s /\
        rh_tensor_rate_tensor_class_le k s c d
        ==> rh_tensor_rate_full_value k s p c <= rh_tensor_rate_full_value k s p d`,
  ASM_SMT_TAC[rh_tensor_rate_tensor_class_le; RH_TENSOR_RATE_FULL_VALUE_TENSOR_CLASS;
              TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_RES; RH_TENSOR_RATE_OBJS_OBJ]);;

let RH_TENSOR_RATE_FULL_NN = prove
 (`!(k:A ring) (s:S->bool) p c.
        tr_schanuel_tensor_price_is_price k p /\ c IN rh_tensor_rate_tensor_classes k s
        ==> &0 <= rh_tensor_rate_full_value k s p c`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_ONTO; RH_TENSOR_RATE_FULL_VALUE_TENSOR_CLASS;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG_RHO]);;

let RH_TENSOR_RATE_FULL_REMOVE_LINEAR = prove
 (`!a b. &0 <= b /\ (!n. a pow n <= (&n + &1) * b pow n) ==> a <= b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `b = (b / a) * a /\ &0 <= b / a /\ abs(b / a) < &1` MP_TAC THENL
   [ASM_SMT_TAC[REAL_DIV_RMUL; REAL_ABS_DIV;
                REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  SPEC_TAC(`b / a`,`r:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `Cx r` LIM_N_TIMES_POWN) THEN MP_TAC(SPEC `Cx r` LIM_POWN) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; LIM_SEQUENTIALLY; dist; GSYM CX_POW; GSYM CX_MUL;
                  GSYM CX_SUB; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2`) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2`) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  ABBREV_TAC `m = N1 + N2:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
  SUBGOAL_THEN `(N1:num) <= m /\ (N2:num) <= m` (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "m" THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_POW_MUL] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((&m + &1) * r pow m) * a pow m < &1 * a pow m` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_SIMP_TAC[REAL_POW_LT] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_TENSOR_RATE_FULL_SANDWICH_IDX = prove
 (`!(k:A ring) (s:S->bool) p (J:idx->bool) c.
        FINITE s /\ ~(s = {}) /\ tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_price_width k p s (\a. a) = &1 /\
        FINITE J /\ ~(J = {}) /\ (!j. j IN J ==> c j IN rh_tensor_rate_tensor_classes k s)
        ==> rh_tensor_rate_full_value k s p (rh_tensor_rate_tensor_class_sum k s J c) <=
            &(CARD J) * sum J (\j. rh_tensor_rate_full_value k s p (c j)) /\
            sum J (\j. rh_tensor_rate_full_value k s p (c j)) <=
            &(CARD J) * rh_tensor_rate_full_value k s p (rh_tensor_rate_tensor_class_sum k s J c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC_ALL RH_TENSOR_RATE_READING_RULES) THEN
    ASM_REWRITE_TAC[rh_tensor_rate_reading_rules] THEN
    DISCH_THEN(MP_TAC o SPECL [`J:idx->bool`; `c:idx->(S)layout#(idx->A)->bool`] o
      CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `L:(S)layout` (X_CHOOSE_THEN `t:idx->idx->A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `rh_tensor_rate_tensor_class_sum k s J (c:idx->(S)layout#(idx->A)->bool) =
      rh_tensor_rate_tensor_class k s
        (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. (t:idx->idx->A) j x)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_DIRECT]THEN
      ASM_SMT_TAC[rh_tensor_rate_tensor_class_sum; RH_TENSOR_RATE_SEMIRING_SUM_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j IN J ==> rh_tensor_rate_full_value k s p (c j) =
                     tr_schanuel_tensor_price_price_rho (k:A ring) (p:(S)layout#(idx->A)->real)
                       (tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(t:idx->idx->A) j))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_TENSOR_RATE_FULL_VALUE_TENSOR_CLASS; RH_TENSOR_RATE_OBJS_RAW]; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_TENSOR_RATE_FULL_VALUE_TENSOR_CLASS; RH_TENSOR_RATE_OBJS_RAW; RING_SUM] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `L:(S)layout`; `J:idx->bool`;
                   `t:idx->idx->A`; `s:S->bool`; `\a:S. a`]
      TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_SUM) THEN
    ASM_SIMP_TAC[IMAGE_ID; REAL_MUL_LID; TR_TENSOR_RPOW_BITS] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:idx` STRIP_ASSUME_TAC) THEN
    TRANS_TAC REAL_LE_TRANS `tr_schanuel_tensor_price_price_rho (k:A ring)
      (p:(S)layout#(idx->A)->real) (tr_schanuel_tensor_price_raw_obj k
      ((L:(S)layout),(t:idx->idx->A) j)) * &(CARD(J:idx->bool))` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SMT_TAC[SUM_POS_BOUND;
      TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG_RHO];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_BOUND; RH_TENSOR_RATE_FULL_MONO; RH_TENSOR_RATE_TENSOR_CLASS_SUM_IN;
              RH_TENSOR_RATE_FULL_LE_SUM]);;

let RH_TENSOR_RATE_FULL_SANDWICH = prove
 (`!(k:A ring) (s:S->bool) p (J:B->bool) c.
        FINITE s /\ ~(s = {}) /\ tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_price_width k p s (\a. a) = &1 /\
        FINITE J /\ ~(J = {}) /\ (!j. j IN J ==> c j IN rh_tensor_rate_tensor_classes k s)
        ==> rh_tensor_rate_full_value k s p (rh_tensor_rate_tensor_class_sum k s J c) <=
            &(CARD J) * sum J (\j. rh_tensor_rate_full_value k s p (c j)) /\
            sum J (\j. rh_tensor_rate_full_value k s p (c j)) <=
            &(CARD J) * rh_tensor_rate_full_value k s p (rh_tensor_rate_tensor_class_sum k s J c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  SUBGOAL_THEN `?e:B->idx. !x y. x IN J /\ y IN J /\ e x = e y ==> x = y`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`J:B->bool`; `ixnums (CARD (J:B->bool))`] CARD_EQ_BIJECTION) THEN
    ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN J ==> (@j'. j' IN J /\ (e:B->idx) j' = e j) = j` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD (IMAGE (e:B->idx) J) = CARD J /\
                (!g:idx->real. sum (IMAGE e J) g = sum J (g o e))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_IMAGE_INJ; SUM_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `p:(S)layout#(idx->A)->real`; `IMAGE (e:B->idx) J`;
                 `\i. (c:B->(S)layout#(idx->A)->bool) (@j. j IN J /\ (e:B->idx) j = i)`]
    RH_TENSOR_RATE_FULL_SANDWICH_IDX) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; o_DEF] THEN
  W(fun (_,w) -> let s1 = rand(rand(lhand(lhand w))) and s2 = rand(rand(lhand(rand w))) in
    SUBGOAL_THEN (mk_eq(s1,s2)) (fun th -> REWRITE_TAC[th])) THENL
   [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_tensor_rate_tensor_class_sum k s (IMAGE (e:B->idx) J)
      (\i. (c:B->(S)layout#(idx->A)->bool) (@j. j IN J /\ e j = i)) =
    rh_tensor_rate_tensor_class_sum k s J c`
  (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[rh_tensor_rate_tensor_class_sum] THEN
  MP_TAC(ISPECL [`rh_tensor_rate_tensor_classes (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_zero (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_one (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_add (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_mul (k:A ring) (s:S->bool)`;
                 `e:B->idx`;
                 `\i. (c:B->(S)layout#(idx->A)->bool) (@j. j IN J /\ (e:B->idx) j = i)`;
                 `J:B->bool`] RH_TENSOR_RATE_SEMIRING_SUM_IMAGE) THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING; RH_TENSOR_RATE_SEMIRING_SUM_EQ]);;

let RH_TENSOR_RATE_FULL_NAT = prove
 (`!(k:A ring) (s:S->bool) p n.
        FINITE s /\ ~(s = {}) /\ tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_price_width k p s (\a. a) = &1
        ==> rh_tensor_rate_full_value k s p (rh_tensor_rate_tensor_class_nat k s n) = &n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_SMT_TAC[rh_tensor_rate_tensor_class_nat; rh_tensor_rate_semiring_nat;
                rh_tensor_rate_semiring_nsmul; RH_TENSOR_RATE_FULL_VALUE_MONOID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_TENSOR_RATE_TENSOR_CLASS_DIAG_FIN; RH_TENSOR_RATE_FULL_VALUE_TENSOR_CLASS;
    RH_TENSOR_RATE_LABEL_IN_OBJS; TR_BASIC_FINITE_IXNUMS] THEN
  SUBGOAL_THEN `~(ixnums n = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_NE;
               TR_BASIC_FINITE_IXNUMS; TR_SCHANUEL_TENSOR_PRICE_PRICE_LABEL; REAL_MUL_LID;
               TR_TENSOR_RPOW_BITS; TR_BASIC_CARD_IXNUMS]);;

let RH_TENSOR_RATE_FULL_VALUE_POW = prove
 (`!(k:A ring) (s:S->bool) p c n.
        tr_schanuel_tensor_price_is_price k p /\ c IN rh_tensor_rate_tensor_classes k s
        ==> rh_tensor_rate_full_value k s p (rh_tensor_rate_tensor_class_pow k s c n) =
            rh_tensor_rate_full_value k s p c pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `s:S->bool` o MATCH_MP RH_TENSOR_RATE_FULL_VALUE_MONOID) THEN
  REWRITE_TAC[rh_tensor_rate_tensor_class_pow] THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[rh_tensor_rate_semiring_pow; real_pow] THEN
  SUBGOAL_THEN `rh_tensor_rate_semiring_pow (rh_tensor_rate_tensor_class_one k s)
                  (rh_tensor_rate_tensor_class_mul k s) c n IN
                rh_tensor_rate_tensor_classes (k:A ring) (s:S->bool)` ASSUME_TAC THENL
   [SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[rh_tensor_rate_semiring_pow; RH_TENSOR_RATE_TENSOR_CLASS_MUL_IN] THEN
    REWRITE_TAC[GSYM RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_ONE] THEN
    MATCH_MP_TAC RH_TENSOR_RATE_TENSOR_CLASS_IN THEN REWRITE_TAC[RH_TENSOR_RATE_OBJS_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MUL_SYM]);;

let RH_TENSOR_RATE_FULL_ADD = prove
 (`!(k:A ring) (s:S->bool) p c d.
        FINITE s /\ ~(s = {}) /\ tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_price_width k p s (\a. a) = &1 /\
        c IN rh_tensor_rate_tensor_classes k s /\ d IN rh_tensor_rate_tensor_classes k s
        ==> rh_tensor_rate_full_value k s p (rh_tensor_rate_tensor_class_add k s c d) =
            rh_tensor_rate_full_value k s p c + rh_tensor_rate_full_value k s p d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_TENSOR_RATE_SEMIRING_NAT_FACTS) THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`rh_tensor_rate_tensor_class_nat (k:A ring) (s:S->bool)`;
                               `rh_tensor_rate_tensor_class_pow (k:A ring) (s:S->bool)`;
                               `c:(S)layout#(idx->A)->bool`; `d:(S)layout#(idx->A)->bool`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TENSOR_RATE_SEMIRING_BINOMIAL_GEN)) THEN
  REWRITE_TAC[rh_tensor_rate_tensor_class_nat; rh_tensor_rate_tensor_class_pow;
              rh_tensor_rate_semiring_pow] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[GSYM rh_tensor_rate_tensor_class_nat;
    GSYM rh_tensor_rate_tensor_class_pow; GSYM rh_tensor_rate_tensor_class_sum]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM rh_tensor_rate_tensor_class_nat;
    GSYM rh_tensor_rate_tensor_class_pow]) THEN
  SUBGOAL_THEN
   `!n. rh_tensor_rate_full_value k s p (rh_tensor_rate_tensor_class_add k s c d) pow n <=
        (&n + &1) * (rh_tensor_rate_full_value k s p c +
                     rh_tensor_rate_full_value k s p d) pow n /\
        (rh_tensor_rate_full_value k s p c + rh_tensor_rate_full_value k s p d) pow n <=
        (&n + &1) * rh_tensor_rate_full_value (k:A ring) (s:S->bool) p
                      (rh_tensor_rate_tensor_class_add k s c d) pow n`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[GSYM RH_TENSOR_RATE_FULL_VALUE_POW; RH_TENSOR_RATE_TENSOR_CLASS_ADD_IN] THEN
    MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `p:(S)layout#(idx->A)->real`; `0..n`;
                   `\i. rh_tensor_rate_tensor_class_mul (k:A ring) (s:S->bool)
                          (rh_tensor_rate_tensor_class_nat k s (binom(n,i)))
                          (rh_tensor_rate_tensor_class_mul k s
                             (rh_tensor_rate_tensor_class_pow k s c i)
                             (rh_tensor_rate_tensor_class_pow k s d (n - i)))`]
      RH_TENSOR_RATE_FULL_SANDWICH) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; NUMSEG_EMPTY; LE_0; NOT_LT; CARD_NUMSEG; SUB_0;
      GSYM REAL_OF_NUM_ADD; RH_TENSOR_RATE_TENSOR_CLASS_MUL_IN;
      REAL_BINOMIAL_THEOREM; RH_TENSOR_RATE_FULL_VALUE_MONOID; RH_TENSOR_RATE_FULL_NAT;
      RH_TENSOR_RATE_FULL_VALUE_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_LE_ANTISYM; RH_TENSOR_RATE_FULL_REMOVE_LINEAR; REAL_LE_ADD;
    RH_TENSOR_RATE_FULL_NN; RH_TENSOR_RATE_TENSOR_CLASS_ADD_IN]);;

let RH_TENSOR_RATE_FULL_IS_POINT = prove
 (`!(k:A ring) (s:S->bool) p.
        FINITE s /\ ~(s = {}) /\ tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_price_width k p s (\a. a) = &1
        ==> rh_tensor_rate_is_point k s (tr_schanuel_tensor_price_price_rho k p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`;
                 `rh_tensor_rate_tensor_class_zero (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_one (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_add (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_mul (k:A ring) (s:S->bool)`;
                 `tr_schanuel_tensor_price_price_rho (k:A ring) (p:(S)layout#(idx->A)->real)`]
    RH_TENSOR_RATE_POINT_IFF) THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING; RH_TENSOR_RATE_TENSOR_CLASS_OPS] THEN
  DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `rh_tensor_rate_full_value (k:A ring) (s:S->bool) (p:(S)layout#(idx->A)->real)` THEN
  ASM_SMT_TAC[rh_tensor_rate_semiring_hom; RH_TENSOR_RATE_FULL_VALUE_MONOID;
    RH_TENSOR_RATE_FULL_ADD; RH_TENSOR_RATE_FULL_NN; RH_TENSOR_RATE_FULL_VALUE_TENSOR_CLASS;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_RES; RH_TENSOR_RATE_OBJS_OBJ]);;

(* ------------------------------------------------------------------------- *)
(* Logarithms, scaling, pullback, normalization.                             *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_FULL_LOG = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) x.
        tr_schanuel_tensor_price_is_price k p /\ x IN tr_schanuel_tensor_price_obj k
        ==> rh_tensor_rate_logb2 (tr_schanuel_tensor_price_price_rho k p x) = p x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ZERO; TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO;
              TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF; RH_TENSOR_RATE_LOGB2_RPOW;
              rh_tensor_rate_logb2; LIB_RLOG_0]);;

let RH_TENSOR_RATE_FULL_SCALE = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) r x.
        tr_schanuel_tensor_price_is_price k p /\ &0 < r /\
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_price_rho k (tr_schanuel_tensor_price_price_scale k p r) x =
            tr_schanuel_tensor_price_price_rho k p x rpow r`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ZERO; RPOW_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF; TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY;
              RPOW_RPOW]);;

let RH_TENSOR_RATE_FULL_COLLAPSED = prove
 (`!(k:A ring) (s:S->bool) p x.
        FINITE s /\ tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_price_width k p s (\a. a) = &0 /\
        x IN rh_tensor_rate_objs k s
        ==> p x = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  UNDISCH_TAC `(x:(S)layout#(idx->A)) IN rh_tensor_rate_objs k s` THEN
  REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_COIN_LARGE) THEN
  ASM_SMT_TAC[LE_REFL; TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG; TR_SCHANUEL_TENSOR_PRICE_PRICE_RES;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
    tr_schanuel_tensor_price_coin; TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_POW; tr_schanuel_tensor_price_price_width]);;

let rh_tensor_rate_full_normalized = new_definition
 `rh_tensor_rate_full_normalized (k:A ring) (s:S->bool) (p:(S)layout#(idx->A)->real) =
    tr_schanuel_tensor_price_price_scale k p
      (inv (tr_schanuel_tensor_price_price_width k p s (\a. a)))`;;

let RH_TENSOR_RATE_FULL_NORMALIZED_PRICE = prove
 (`!(k:A ring) (s:S->bool) p.
        tr_schanuel_tensor_price_is_price k p /\
        &0 < tr_schanuel_tensor_price_price_width k p s (\a. a)
        ==> tr_schanuel_tensor_price_is_price k (rh_tensor_rate_full_normalized k s p)`,
  ASM_SMT_TAC[rh_tensor_rate_full_normalized; TR_SCHANUEL_TENSOR_PRICE_PRICE_SCALE;
    REAL_LE_INV_EQ]);;

let RH_TENSOR_RATE_FULL_NORM_WIDTH = prove
 (`!(k:A ring) (s:S->bool) p.
        tr_schanuel_tensor_price_is_price k p /\
        &0 < tr_schanuel_tensor_price_price_width k p s (\a. a)
        ==> tr_schanuel_tensor_price_price_width k (rh_tensor_rate_full_normalized k s p)
              s (\a. a) = &1`,
  ASM_SMT_TAC[rh_tensor_rate_full_normalized; TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_SCALE;
              REAL_MUL_LINV]);;

let RH_TENSOR_RATE_FULL_NORM_UN = prove
 (`!(k:A ring) (s:S->bool) p x.
        tr_schanuel_tensor_price_is_price k p /\
        &0 < tr_schanuel_tensor_price_price_width k p s (\a. a) /\
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_price_width k p s (\a. a) *
            rh_tensor_rate_full_normalized k s p x = p x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_tensor_rate_full_normalized;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY;
               REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Scaled prices, rates and the soft max law.                                *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_FULL_SCALED = prove
 (`!(k:A ring) (s:S->bool) p.
        FINITE s /\ tr_schanuel_tensor_price_is_price k p
        ==> rh_tensor_rate_scaled k s p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_scaled] THEN
  ASM_CASES_TAC `s:S->bool = {}` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM; SUBSET_EMPTY] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_EMPTY_SITES];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG; RH_TENSOR_RATE_FULL_IS_POINT;
    RH_TENSOR_RATE_FULL_NORMALIZED_PRICE; RH_TENSOR_RATE_FULL_NORM_WIDTH; RH_TENSOR_RATE_OBJS_OBJ;
    RH_TENSOR_RATE_FULL_LOG; RH_TENSOR_RATE_FULL_NORM_UN; RH_TENSOR_RATE_FULL_COLLAPSED]);;

let RH_TENSOR_RATE_FULL_SOFT_ZERO = prove
 (`!(k:A ring) (s:S->bool) p (J:idx->bool) (L:(S)layout) (t:idx->idx->A) b.
        FINITE s /\ ~(s = {}) /\ tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_tensor_price_price_width k p s (\a. a) = &0 /\
        FINITE J /\ tr_tensor_layout_supp L SUBSET s /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!a. a IN s ==> rh_tensor_rate_reads k J L t a)
        ==> (tr_schanuel_tensor_price_price_rho k p
               (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x))) <= b <=>
             &0 <= b /\
             !j. j IN J ==> tr_schanuel_tensor_price_price_rho k p
                              (tr_schanuel_tensor_price_raw_obj k (L,t j)) <= b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  SUBGOAL_THEN
   `(!j. j IN J ==> tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(t:idx->idx->A) j) IN
                    tr_schanuel_tensor_price_obj k) /\
    tr_schanuel_tensor_price_raw_obj k (L,(\x. ring_sum k J (\j. t j x))) IN
    tr_schanuel_tensor_price_obj k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RH_TENSOR_RATE_OBJS_OBJ; RH_TENSOR_RATE_OBJS_RAW; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J ==> tr_schanuel_tensor_price_price_rho k p
                     (tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(t:idx->idx->A) j)) <=
                   tr_schanuel_tensor_price_price_rho k p
                     (tr_schanuel_tensor_price_raw_obj k (L,(\x. ring_sum k J (\j. t j x))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_RES THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `s:S->bool`;
                   `tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(t:idx->idx->A) j)`;
                   `tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),
                      (\x. ring_sum k J (\j. (t:idx->idx->A) j x)))`]
      RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE) THEN
    ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_RAW; RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TENSOR_RATE_TENSOR_CLASS_DIRECT) th])THEN
    MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `J:idx->bool`;
                   `\j. rh_tensor_rate_tensor_class k (s:S->bool)
                          (tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(t:idx->idx->A) j))`;
                   `j:idx`] RH_TENSOR_RATE_FULL_LE_SUM) THEN
    ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_IN; RH_TENSOR_RATE_OBJS_RAW];
    ALL_TAC] THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG_RHO];
    STRIP_TAC THEN ASM_CASES_TAC `J:idx->bool = {}` THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; RING_SUM_CLAUSES;
       TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ZERO];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_SUM; IMAGE_ID; REAL_MUL_LZERO; RPOW_0]]);;

let RH_TENSOR_RATE_FULL_SOFT_POS = prove
 (`!(k:A ring) (s:S->bool) p (J:idx->bool) (L:(S)layout) (t:idx->idx->A).
        FINITE s /\ ~(s = {}) /\ tr_schanuel_tensor_price_is_price k p /\
        &0 < tr_schanuel_tensor_price_price_width k p s (\a. a) /\
        FINITE J /\ tr_tensor_layout_supp L SUBSET s /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!a. a IN s ==> rh_tensor_rate_reads k J L t a)
        ==> tr_schanuel_tensor_price_price_rho k p
              (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x))) rpow
            inv(tr_schanuel_tensor_price_price_width k p s (\a. a)) =
            sum J (\j. tr_schanuel_tensor_price_price_rho k p
                         (tr_schanuel_tensor_price_raw_obj k (L,t j)) rpow
                       inv(tr_schanuel_tensor_price_price_width k p s (\a. a)))`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw; RING_SUM;
    REAL_LT_INV_EQ; RH_TENSOR_RATE_FULL_IS_POINT; RH_TENSOR_RATE_FULL_NORMALIZED_PRICE;
    RH_TENSOR_RATE_FULL_NORM_WIDTH; rh_tensor_rate_is_point; rh_tensor_rate_full_normalized;
    RH_TENSOR_RATE_FULL_SCALE; SUM_EQ]);;

let RH_TENSOR_RATE_FULL_SOFT = prove
 (`!(k:A ring) (s:S->bool) p (J:idx->bool) (L:(S)layout) (t:idx->idx->A).
        FINITE s /\ ~(s = {}) /\ tr_schanuel_tensor_price_is_price k p /\
        FINITE J /\ tr_tensor_layout_supp L SUBSET s /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!a. a IN s ==> rh_tensor_rate_reads k J L t a)
        ==> rh_tensor_rate_soft_eq J (tr_schanuel_tensor_price_price_width k p s (\a. a))
              (tr_schanuel_tensor_price_price_rho k p
                 (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x))))
              (\j. tr_schanuel_tensor_price_price_rho k p
                     (tr_schanuel_tensor_price_raw_obj k (L,t j)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_soft_eq] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_FULL_SOFT_POS; RH_TENSOR_RATE_FULL_SOFT_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG]);;

let RH_TENSOR_RATE_FULL_RATES = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real).
        tr_schanuel_tensor_price_is_price k p ==> rh_tensor_rate_is_rates k (:S) p`,
  SIMP_TAC[rh_tensor_rate_is_rates; RH_TENSOR_RATE_FULL_SCALED]);;

let RH_TENSOR_RATE_FULL_DIRECT = prove
 (`!(k:A ring) p (Is:B->bool) (g:B->S) (J:idx->bool) (L:(S)layout) (t:idx->idx->A).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE Is /\ ~(Is = {}) /\ FINITE J /\
        tr_tensor_layout_supp L SUBSET IMAGE g Is /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!i. i IN Is ==> rh_tensor_rate_reads k J L t (g i))
        ==> rh_tensor_rate_soft_eq J (tr_schanuel_tensor_price_price_width k p Is g)
              (tr_schanuel_tensor_price_price_rho k p
                 (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x))))
              (\j. tr_schanuel_tensor_price_price_rho k p
                     (tr_schanuel_tensor_price_raw_obj k (L,t j)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_price_width (k:A ring) p (Is:B->bool) (g:B->S) =
                tr_schanuel_tensor_price_price_width k p (IMAGE g Is) (\a. a)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LE_ANTISYM; TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO; FINITE_IMAGE;
      IMAGE_ID; SUBSET_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_FULL_SOFT; FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE]);;
