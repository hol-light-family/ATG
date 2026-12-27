(* ========================================================================= *)
(* Rank bounds from halving sets. Let G be a finitely generated abelian      *)
(* group with no element of order 4, S a finite set covering G modulo        *)
(* squares, and T a finite set of elements of order dividing 2. Then         *)
(* 2^r |T| <= |S| for every independent family of r elements                 *)
(* (GROUP_HALVING_INDEPENDENT), so 2^(rank G) |T| <= |S|                     *)
(* (GROUP_RANK_HALVING_BOUND).                                               *)
(*                                                                           *)
(* The proof transports the count along the library's structure theorem      *)
(* G = Z/d_1 x ... x Z/d_n.                                                  *)
(* - An independent family is no larger than the set of free coordinates.    *)
(* - The 0/1 vectors on r free coordinates, shifted by T, give 2^r |T|       *)
(*   elements that are pairwise incongruent modulo squares.                  *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 46 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/rankpx.ml";;
needs "Elliptic/mordellweil.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_rankbound_iface = !the_interface;;
let ellport_rankbound_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Independent families in products of integer_mod_groups.                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* An independent family in prod_{i=1..n} Z/d_i has at most as many elements *)
(* as there are free coordinates (d i = 0). Otherwise a nontrivial integer   *)
(* combination L vanishes at the free coordinates, and L^m = 1 for m the     *)
(* product of the nonzero d i.                                               *)
(* ------------------------------------------------------------------------- *)

let SFA_GROUP_LINCOMB_PRODUCT_GROUP = prove
 (`!k (G:K->A group) (P:num->K->A) c r.
        group_lincomb (product_group k G) P c r =
        RESTRICTION k (\i. group_lincomb (G i) (\j. P j i) c r)`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[group_lincomb; PRODUCT_GROUP; GROUP_ZPOW_PRODUCT_GROUP;
    RESTRICTION_EXTENSION; RESTRICTION]);;

let SFA_GROUP_LINCOMB_INTEGER_MOD_GROUP = prove
 (`!n (P:num->int) c r.
        group_lincomb (integer_mod_group n) P c r =
        isum {j | j < r} (\j. c j * P j) rem &n`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_lincomb; INTEGER_MOD_GROUP;
    GROUP_ZPOW_INTEGER_MOD_GROUP; RANKEX_ISUM_NUMSEG_LT_SUC; NUMSEG_CLAUSES_LT;
    ISUM_CLAUSES; INT_REM_ZERO; INT_ADD_REM]);;

let PRODUCT_INTEGER_MOD_INDEPENDENT_BOUND = prove
 (`!n d (P:num->num->int) r.
        group_independent
         (product_group (1..n) (\i. integer_mod_group(d i))) P r
        ==> r <= CARD {i | i IN 1..n /\ d i = 0}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE {i | i IN 1..n /\ (d:num->num) i = 0}` ASSUME_TAC
  THENL [SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG]; ALL_TAC] THEN
  ABBREV_TAC `s = CARD {i | i IN 1..n /\ (d:num->num) i = 0}` THEN
  SUBGOAL_THEN
   `?g:num->num. !i. i IN 1..n /\ (d:num->num) i = 0
                    ==> ?k:num. k < s /\ g k = i`
  (X_CHOOSE_THEN `g:num->num` (LABEL_TAC "g")) THENL
   [ASM_SMT_TAC[HAS_SIZE_INDEX; HAS_SIZE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:num`; `{j:num | j < r}`;
                 `\j k. (P:num->num->int) j ((g:num->num) k)`]
    INT_LINEAR_DEPENDENCE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) (LABEL_TAC "c"))) THEN
  MP_TAC(ISPECL
   [`product_group (1..n) (\i. integer_mod_group((d:num->num) i))`;
    `P:num->num->int`; `r:num`; `c:num->int`;
    `nproduct (1..n) (\i. if (d:num->num) i = 0 then 1 else d i)`]
    GROUP_INDEPENDENT_TORSION) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[ABELIAN_PRODUCT_GROUP; ABELIAN_INTEGER_MOD_GROUP] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NPRODUCT_POS_LT; FINITE_NUMSEG];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_POW_PRODUCT_GROUP; SFA_GROUP_LINCOMB_PRODUCT_GROUP;
    PRODUCT_GROUP; INTEGER_MOD_GROUP; GROUP_POW_INTEGER_MOD_GROUP;
    SFA_GROUP_LINCOMB_INTEGER_MOD_GROUP; RESTRICTION_EXTENSION;
    RESTRICTION] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(d:num->num) i = 0` THEN ASM_REWRITE_TAC[INT_REM_0] THENL
   [REMOVE_THEN "g" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST_ALL_TAC o SYM))) THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[INT_REM_EQ_0] THEN MATCH_MP_TAC INT_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[GSYM num_divides; GSYM NPRODUCT_DELETE; FINITE_NUMSEG] THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Congruences modulo squares in products of integer_mod_groups.             *)
(* ------------------------------------------------------------------------- *)

let SFB_IN_CARRIER = prove
 (`!n x. x IN group_carrier(integer_mod_group n) <=>
         n = 0 \/ &0 <= x /\ x < &n`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN
  ASM_SIMP_TAC[INTEGER_MOD_GROUP; IN_UNIV; LE_1; IN_ELIM_THM]);;

let SFB_DIVIDES_4 = prove
 (`!D y:int. ~(&4 divides D) /\ D divides &4 * y ==> D divides &2 * y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_TAC `c:int`)) THEN
  MP_TAC(SPECL [`c:int`; `&2:int`] INT_DIVISION_SIMP) THEN
  DISJ_CASES_THEN SUBST1_TAC (SPEC `c:int` INT_REM_2_CASES) THEN
  DISCH_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `c div &2` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    EXISTS_TAC `y - &2 * y * c div &2 + D * (c div &2) pow 2` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING]);;

let SFB_INT_DIV4 = INTEGER_RULE
 `!m a b c u:int.
        m divides u * a /\ m divides u * b /\ (a == b + u * c) (mod m)
        ==> m divides (u * u) * c`;;

let SFB_INT_CANCEL = INTEGER_RULE
 `!m a b c:int. (a == b + c) (mod m) /\ m divides c ==> (a == b) (mod m)`;;

let SFB_CONG_HALVE = prove
 (`!D t t' y:int.
        ~(&4 divides D) /\ D divides &2 * t /\ D divides &2 * t' /\
        (t == t' + &2 * y) (mod D)
        ==> (t == t') (mod D)`,
  ASM_SMT_TAC[SFB_INT_CANCEL; SFB_DIVIDES_4; SFB_INT_DIV4]);;

let SFB_HALVING_COORD = prove
 (`!D:num t t' y:int a b.
        (~(D = 0) ==> ~(4 divides D)) /\
        (a ==> D = 0) /\ (b ==> D = 0) /\
        t IN group_carrier(integer_mod_group D) /\
        t' IN group_carrier(integer_mod_group D) /\
        (&2 * t) rem &D = &0 /\ (&2 * t') rem &D = &0 /\
        (t + (if a then &1 else &0)) rem &D =
        ((t' + (if b then &1 else &0)) rem &D + (&2 * y) rem &D) rem &D
        ==> (a <=> b) /\ t = t'`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `D = 0` THEN
  ASM_REWRITE_TAC[INT_REM_0; SFB_IN_CARRIER] THENL
   [ASM_SMT_TAC[];
    ASM_CASES_TAC `a:bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[INT_ADD_RID; INT_ADD_REM] THEN
    REWRITE_TAC[INT_REM_EQ; INT_REM_EQ_0; num_divides] THEN
    ASM_SMT_TAC[INT_CONG_IMP_EQ; SFB_CONG_HALVE]]);;

let PRODUCT_INTEGER_MOD_NO4 = prove
 (`!n d.
        (!x. x IN group_carrier
                    (product_group (1..n) (\i. integer_mod_group(d i))) /\
             group_pow (product_group (1..n) (\i. integer_mod_group(d i)))
                       x 4 =
             group_id (product_group (1..n) (\i. integer_mod_group(d i)))
             ==> group_pow
                  (product_group (1..n) (\i. integer_mod_group(d i))) x 2 =
                 group_id
                  (product_group (1..n) (\i. integer_mod_group(d i))))
        ==> !i. i IN 1..n /\ ~(d i = 0) ==> ~(4 divides d i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
  STRIP_TAC THEN REWRITE_TAC[divides; NOT_EXISTS_THM] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION (1..n) (\j. if j = i then &m else &0:int)`) THEN
  SIMP_TAC[PRODUCT_GROUP; GROUP_POW_PRODUCT_GROUP;
    RESTRICTION_IN_CARTESIAN_PRODUCT; INTEGER_MOD_GROUP;
    GROUP_POW_INTEGER_MOD_GROUP; RESTRICTION_EXTENSION; RESTRICTION;
    NOT_IMP] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INTEGER_MOD_GROUP_0; SFB_IN_CARRIER; INT_OF_NUM_LE;
                    INT_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INT_REM_ZERO; INT_OF_NUM_MUL;
                    MULT_CLAUSES; INT_REM_REFL];
    ASM_SMT_TAC[INT_OF_NUM_MUL; INT_OF_NUM_REM; MOD_LT]]);;

let PRODUCT_INTEGER_MOD_UNIT_IN = prove
 (`!n d K.
        K SUBSET {i | i IN 1..n /\ d i = 0}
        ==> RESTRICTION (1..n) (\i. if i IN K then &1 else &0) IN
            group_carrier(product_group (1..n) (\i. integer_mod_group(d i)))`,
  ASM_SMT_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT;
    SFB_IN_CARRIER]);;

let PRODUCT_INTEGER_MOD_HALVING = prove
 (`!n d K K' (t:num->int) t' y.
        (!i. i IN 1..n /\ ~(d i = 0) ==> ~(4 divides d i)) /\
        K SUBSET {i | i IN 1..n /\ d i = 0} /\
        K' SUBSET {i | i IN 1..n /\ d i = 0} /\
        t IN group_carrier
              (product_group (1..n) (\i. integer_mod_group(d i))) /\
        t' IN group_carrier
               (product_group (1..n) (\i. integer_mod_group(d i))) /\
        y IN group_carrier
              (product_group (1..n) (\i. integer_mod_group(d i))) /\
        group_pow (product_group (1..n) (\i. integer_mod_group(d i))) t 2 =
        group_id (product_group (1..n) (\i. integer_mod_group(d i))) /\
        group_pow (product_group (1..n) (\i. integer_mod_group(d i))) t' 2 =
        group_id (product_group (1..n) (\i. integer_mod_group(d i))) /\
        group_mul (product_group (1..n) (\i. integer_mod_group(d i))) t
         (RESTRICTION (1..n) (\i. if i IN K then &1 else &0)) =
        group_mul (product_group (1..n) (\i. integer_mod_group(d i)))
         (group_mul (product_group (1..n) (\i. integer_mod_group(d i))) t'
           (RESTRICTION (1..n) (\i. if i IN K' then &1 else &0)))
         (group_pow (product_group (1..n) (\i. integer_mod_group(d i))) y 2)
        ==> K = K' /\ t = t'`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[PRODUCT_GROUP; GROUP_POW_PRODUCT_GROUP; IN_CARTESIAN_PRODUCT;
    INTEGER_MOD_GROUP; GROUP_POW_INTEGER_MOD_GROUP; RESTRICTION_EXTENSION;
    RESTRICTION] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN 1..n ==> ((i IN K <=> i IN K') /\ (t:num->int) i = t' i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SFB_HALVING_COORD];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `1..n` THEN
    ASM_SIMP_TAC[IN]]);;

(* ------------------------------------------------------------------------- *)
(* The order of G/2G bounds the rank.                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The order of G/2G bounds the rank. Let G be a finitely generated abelian  *)
(* group with no element of order 4, S a finite set covering G modulo        *)
(* squares, T a finite set of elements of order dividing 2, and P(0..r-1)    *)
(* independent. Then 2^r |T| <= |S|. Along G = prod_{i=1..n} Z/d_i, choose   *)
(* r free coordinates J (d i = 0); the elements t + e_K (t in T, K a subset  *)
(* of J, e_K the 0/1 vector of K) are pairwise incongruent modulo squares,   *)
(* so choosing s in S with t + e_K = s + 2y is an injection into S.          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Counting: an injection of {K | K SUBSET J} CROSS T into S, for any        *)
(* abelian group, given the incongruence of the t e(K).                      *)
(* ------------------------------------------------------------------------- *)

let SFG_SQUARE_SHIFT = prove
 (`!G s u v:A.
        abelian_group G /\ s IN group_carrier G /\ u IN group_carrier G /\
        v IN group_carrier G
        ==> group_mul G (group_mul G s (group_pow G v 2))
                        (group_pow G (group_mul G u (group_inv G v)) 2) =
            group_mul G s (group_pow G u 2)`,
  ASM_SMT_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_POW;
    ABELIAN_GROUP_MUL_POW; abelian_group; GROUP_MUL_LINV;
    GROUP_MUL_RID]);;

let SFG_SQUARE_CLASS_EQ = prove
 (`!G a b s u v:A.
        abelian_group G /\ s IN group_carrier G /\ u IN group_carrier G /\
        v IN group_carrier G /\
        group_mul G s (group_pow G u 2) = a /\
        group_mul G s (group_pow G v 2) = b
        ==> a = group_mul G b
                 (group_pow G (group_mul G u (group_inv G v)) 2)`,
  ASM_SMT_TAC[SFG_SQUARE_SHIFT]);;

let SFG_HALVING_COUNT = prove
 (`!G:A group S U (e:(B->bool)->A) J r.
        abelian_group G /\ FINITE S /\ S SUBSET group_carrier G /\
        FINITE U /\ U SUBSET group_carrier G /\ J HAS_SIZE r /\
        (!K. K SUBSET J ==> e K IN group_carrier G) /\
        (!x. x IN group_carrier G
             ==> ?s y. s IN S /\ y IN group_carrier G /\
                       x = group_mul G s (group_pow G y 2)) /\
        (!K K' t t' y.
             K SUBSET J /\ K' SUBSET J /\ t IN U /\ t' IN U /\
             y IN group_carrier G /\
             group_mul G t (e K) =
             group_mul G (group_mul G t' (e K')) (group_pow G y 2)
             ==> K = K' /\ t = t')
        ==> 2 EXP r * CARD U <= CARD S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))) THEN
  SUBGOAL_THEN
   `2 EXP r * CARD(U:A->bool) = CARD({K:B->bool | K SUBSET J} CROSS U)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CARD_CROSS; FINITE_POWERSET; CARD_POWERSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE({K:B->bool | K SUBSET J} CROSS (U:A->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_POWERSET]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "inj")) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`sf:A->A`; `yf:A->A`] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `!x. x IN group_carrier G
          ==> (sf:A->A) x IN S /\ (yf:A->A) x IN group_carrier G /\
              group_mul G (sf x) (group_pow G (yf x) 2) = x`
    (LABEL_TAC "cov") THENL [MP_TAC th THEN MESON_TAC[]; ALL_TAC]) THEN
  TRANS_TAC LE_TRANS
   `CARD(IMAGE (\p:(B->bool)#A. (sf:A->A)
            (group_mul G (SND p) ((e:(B->bool)->A) (FST p))))
          ({K:B->bool | K SUBSET J} CROSS U))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS;
      IN_ELIM_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`K:B->bool`; `t:A`; `K':B->bool`; `t':A`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "inj" MATCH_MP_TAC THEN
    EXISTS_TAC
     `group_mul G ((yf:A->A) (group_mul G t ((e:(B->bool)->A) K)))
                  (group_inv G (yf (group_mul G t' (e K'))))` THEN
    ASM_SMT_TAC[GROUP_MUL; GROUP_INV; SFG_SQUARE_CLASS_EQ];
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE;
      FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    ASM_SMT_TAC[GROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Transfer along an isomorphism (f,g) between G and H.                      *)
(* ------------------------------------------------------------------------- *)

let SFG_NO4_MONO = prove
 (`!G:A group H:B group g.
        group_monomorphism(H,G) g /\
        (!x. x IN group_carrier G /\ group_pow G x 4 = group_id G
             ==> group_pow G x 2 = group_id G)
        ==> !y. y IN group_carrier H /\ group_pow H y 4 = group_id H
                ==> group_pow H y 2 = group_id H`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_monomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "hg") (LABEL_TAC "inj")) (LABEL_TAC "no4")) THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:B->A) y IN group_carrier G` ASSUME_TAC THENL
   [USE_THEN "hg" (MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW; GROUP_HOMOMORPHISM_OF_ID; GROUP_POW]);;

let SFG_ISO_HALVING = prove
 (`!G:A group H:B group f g (e:(C->bool)->B) J U.
        group_isomorphisms(G,H) (f,g) /\ U SUBSET group_carrier G /\
        (!t. t IN U ==> group_pow G t 2 = group_id G) /\
        (!K. K SUBSET J ==> e K IN group_carrier H) /\
        (!K K' t t' y.
             K SUBSET J /\ K' SUBSET J /\
             t IN group_carrier H /\ t' IN group_carrier H /\
             y IN group_carrier H /\
             group_pow H t 2 = group_id H /\ group_pow H t' 2 = group_id H /\
             group_mul H t (e K) =
             group_mul H (group_mul H t' (e K')) (group_pow H y 2)
             ==> K = K' /\ t = t')
        ==> !K K' t t' y.
             K SUBSET J /\ K' SUBSET J /\ t IN U /\ t' IN U /\
             y IN group_carrier G /\
             group_mul G t (g(e K)) =
             group_mul G (group_mul G t' (g(e K'))) (group_pow G y 2)
             ==> K = K' /\ t = t'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_isomorphisms] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "hf") (CONJUNCTS_THEN2 (LABEL_TAC "hg")
      (CONJUNCTS_THEN2 (LABEL_TAC "gf") (LABEL_TAC "fg"))))
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tor")
      (CONJUNCTS_THEN2 (LABEL_TAC "ein") (LABEL_TAC "inj"))))) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")))))) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G ==> (f:A->B) x IN group_carrier H`
  ASSUME_TAC THENL
   [USE_THEN "hf" (MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW; GROUP_HOMOMORPHISM_OF_ID;
    GROUP_HOMOMORPHISM_MUL; GROUP_MUL; GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* The main results.                                                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_HALVING_INDEPENDENT = prove
 (`!G:A group S T P r.
        abelian_group G /\ finitely_generated_group G /\
        (!x. x IN group_carrier G /\ group_pow G x 4 = group_id G
             ==> group_pow G x 2 = group_id G) /\
        FINITE S /\ S SUBSET group_carrier G /\
        (!x. x IN group_carrier G
             ==> ?s y. s IN S /\ y IN group_carrier G /\
                       x = group_mul G s (group_pow G y 2)) /\
        FINITE T /\ T SUBSET group_carrier G /\
        (!t. t IN T ==> group_pow G t 2 = group_id G) /\
        group_independent G P r
        ==> 2 EXP r * CARD T <= CARD S`,
  MAP_EVERY X_GEN_TAC
   [`G:A group`; `S:A->bool`; `U:A->bool`; `P:num->A`; `r:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "no4") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cov")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "tor") ASSUME_TAC))))))))) THEN
  MP_TAC(SPEC_ALL
    FINITELY_GENERATED_ABELIAN_GROUP_AS_PRODUCT_OF_INTEGER_MOD_GROUPS) THEN
  ASM_REWRITE_TAC[isomorphic_group; group_isomorphism;
                  LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "iso") THEN
  SUBGOAL_THEN `!i. i IN 1..n /\ ~((d:num->num) i = 0) ==> ~(4 divides d i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PRODUCT_INTEGER_MOD_NO4; SFG_NO4_MONO;
      GROUP_ISOMORPHISM_IMP_MONOMORPHISM; group_isomorphism;
      GROUP_ISOMORPHISMS_SYM];
    REMOVE_THEN "no4" (K ALL_TAC)] THEN
  SUBGOAL_THEN `r <= CARD {i | i IN 1..n /\ (d:num->num) i = 0}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PRODUCT_INTEGER_MOD_INDEPENDENT_BOUND;
      GROUP_INDEPENDENT_MONOMORPHIC_IMAGE; GROUP_ISOMORPHISM_IMP_MONOMORPHISM;
        group_isomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPEC `{i | i IN 1..n /\ (d:num->num) i = 0}` CHOOSE_SUBSET) THEN
  SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
  DISCH_THEN(MP_TAC o SPEC `r:num`) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!K. K SUBSET J
        ==> RESTRICTION (1..n) (\i. if i IN K then &1 else &0) IN
            group_carrier
             (product_group (1..n) (\i. integer_mod_group((d:num->num) i)))`
  (LABEL_TAC "ein") THENL
   [ASM_SMT_TAC[PRODUCT_INTEGER_MOD_UNIT_IN; SUBSET_TRANS];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`G:A group`; `S:A->bool`; `U:A->bool`;
    `\K. (g:(num->int)->A)
           (RESTRICTION (1..n) (\i. if i IN K then &1 else &0))`;
    `J:num->bool`; `r:num`] SFG_HALVING_COUNT) THEN
  ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `K:num->bool` THEN DISCH_TAC THEN
    USE_THEN "iso"
     (MP_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[group_isomorphisms]) THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    MP_TAC(ISPECL
     [`G:A group`;
      `product_group (1..n) (\i. integer_mod_group((d:num->num) i))`;
      `f:A->num->int`; `g:(num->int)->A`;
      `\K. RESTRICTION (1..n) (\i. if i IN K then &1 else (&0:int))`;
      `J:num->bool`; `U:A->bool`] SFG_ISO_HALVING) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(SPEC_ALL PRODUCT_INTEGER_MOD_HALVING) THEN
    ASM_SMT_TAC[]]);;

let GROUP_RANK_HALVING_BOUND = prove
 (`!G:A group S T.
        abelian_group G /\ finitely_generated_group G /\
        (!x. x IN group_carrier G /\ group_pow G x 4 = group_id G
             ==> group_pow G x 2 = group_id G) /\
        FINITE S /\ S SUBSET group_carrier G /\
        (!x. x IN group_carrier G
             ==> ?s y. s IN S /\ y IN group_carrier G /\
                       x = group_mul G s (group_pow G y 2)) /\
        FINITE T /\ T SUBSET group_carrier G /\
        (!t. t IN T ==> group_pow G t 2 = group_id G)
        ==> 2 EXP (group_rank G) * CARD T <= CARD S`,
  ASM_SMT_TAC[FINITELY_GENERATED_GROUP_RANK; GROUP_HALVING_INDEPENDENT]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_rankbound_iface;;
type_invention_error := ellport_rankbound_tie;;
