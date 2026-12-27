(* ========================================================================= *)
(* Backs. The rear taps of a product presentation as a sum of taps of the    *)
(* coordinates at the rear sites; the exact ordinary price of full taps      *)
(* with backs; typed rear taps are free with backs; the ordinary price with  *)
(* backs and the stage at scale r do not depend on the presentation of the   *)
(* environment.                                                              *)
(*                                                                           *)
(*   beal_cone_proof_coord R i         the i-th coordinate of an assignment  *)
(*   beal_cone_proof_stage L X b R r   the stage at scale r                  *)
(* No statement of this file uses a law of Beal/beal_cone.ml.                *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_price.ml, Beal/beal_cone_rear.ml).       *)
(* - beal_cone_proof_coord R i x is                                          *)
(*   ixapp (beal_cone_rows_index R) (beal_cone_rows_equiv R x) i (the term   *)
(*   written out in beal_cone_rows_backs); BEAL_CONE_PROOF_COORD gives the   *)
(*   function beal_cone_proof_coord R i as that lambda term.                 *)
(* - beal_cone_proof_stage: L and the carrier X are arguments;               *)
(*   BEAL_CONE_PROOF_STAGE gives the function beal_cone_proof_stage L X b R  *)
(*   as the lambda term \r. ord (b backed at r) - r * base, the form in      *)
(*   which the law BEAL_CONE_COSTS_TENDSTO_COST of Beal/beal_cone.ml is      *)
(*   written.                                                                *)
(* - BEAL_CONE_PROOF_PRICE_ADD_SUM, _PRICE_FREE_SUM: the commutative monoid  *)
(*   is a monoid on a carrier, beal_cone_cmonoid (cr,add,z) of               *)
(*   Beal/beal_cone_support.ml, the sum is beal_cone_csum (cr,add,z) J v     *)
(*   over a finite set J of any type; the bound variable c of the            *)
(*   hypothesis ranges over the carrier. For the monoid of the bodies on X   *)
(*   (the only use) the instances are stated:                                *)
(*   BEAL_CONE_PROOF_PRICE_ADD_SUM_BODY, _PRICE_FREE_SUM_BODY.               *)
(* - BEAL_CONE_PROOF_TAPS_LE_SUM: the family g is g:C->idx->D into one type  *)
(*   D (as in BEAL_CONE_PROOF_TAPS_SPLIT; the users take coordinates, which  *)
(*   are idx).                                                               *)
(* - An isomorphism e of the environments of R and R' is                     *)
(*   beal_cone_env_is_iso (beal_cone_rows_env R) (beal_cone_rows_env R') e   *)
(*   (it contains BIJ e X Y for valid rows on X, Y).                         *)
(* - BEAL_CONE_PROOF_ORD_ISO, _STAGE_ISO have both hypotheses ~(X = {}) and  *)
(*   ~(Y = {}) (each follows from the other through the bijection).          *)
(* Inputs: Beal/beal_cone_rear.ml (beal_cone_proof_tail,                     *)
(* BEAL_CONE_PROOF_WIDTH_ZERO_TAIL, _WIDTH_TAIL_UNION, _TAIL_NE);            *)
(* Beal/beal_cone_mix.ml (BEAL_CONE_PROOF_ORD_TAPS_IMAGE; through it         *)
(* Beal/beal_cone_ordinary.ml: BEAL_CONE_PROOF_ORD_MONO, _ORD_EQUIV,         *)
(* _ORD_PI, _ORD_TAPS, and Beal/beal_cone_hold.ml: beal_cone_proof_holds,    *)
(* BEAL_CONE_PROOF_TAPS_SPLIT); Beal/beal_cone_support.ml (beal_cone_csum)   *)
(* through the cone files.                                                   *)
(* The proofs. BEAL_CONE_PROOF_TAPS_LE_SUM: BEAL_CONE_BODY_VIEW_JOIN and     *)
(* _VIEW_MONO; BEAL_CONE_PROOF_BACK_SUM: BEAL_CONE_ROWS_VIEW_BACKS (the same *)
(* sum with single taps, Beal/beal_cone_price.ml) and                        *)
(* BEAL_CONE_BODY_TAPS_EQ_SUM, _SUM_MAP, _MAP_TAPS, _MAP_TAP;                *)
(* BEAL_CONE_PROOF_ORD_BACKED_TAPS:                                          *)
(* BEAL_CONE_PROOF_TAPS_SPLIT along the coordinates, _BACK_SUM, the sum of   *)
(* the two sums (BEAL_CONE_BACK_SUM_ADD) with BEAL_CONE_BODY_TAPS_UNION,     *)
(* the result as the pullback along the row equivalence of the sum of the    *)
(* pulled back coordinate taps, then BEAL_CONE_PROOF_ORD_EQUIV, _ORD_PI,     *)
(* _ORD_TAPS; BEAL_CONE_PROOF_FREE_REAR: the sum is over the finite set of   *)
(* the indices i of R with beal_cone_sector_le (beal_cone_rows_tag R i) si;  *)
(* BEAL_CONE_PROOF_LE_ISO, _ORD_ISO: the inverse of the bijection e is       *)
(* chosen by @, and the symmetry of isomorphisms is                          *)
(* BEAL_CONE_ENV_IS_ISO_SYMM.                                                *)
(* Auxiliary lemma: BEAL_CONE_BACK_SUM_ADD (the finite sum of pointwise      *)
(* sums of two families of bodies).                                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_rear.ml";;
needs "Beal/beal_cone_mix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Holding is transitive; adding several increments successively.            *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_PROOF_HOLDS_TRANS = prove
 (`!(L:beal_pm) X b c d.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body L X d /\
        beal_cone_proof_holds L X b c /\ beal_cone_proof_holds L X c d
        ==> beal_cone_proof_holds L X b d`,
  ASM_SMT_TAC[BEAL_CONE_PROOF_HOLDS_MONO; beal_cone_proof_holds;
    BEAL_CONE_BODY_LE_ADD; BEAL_CONE_BODY_ADD_SYM]);;

(* Add several increments successively. The hypothesis allows an extra       *)
(* summand during each increase (e.g., already includes earlier increments)  *)
let BEAL_CONE_PROOF_PRICE_ADD_SUM = prove
 (`!(cr:M->bool) add z (price:M->real) b (J:K->bool) v d.
        beal_cone_cmonoid (cr,add,z) /\ b IN cr /\ FINITE J /\
        (!i. i IN J ==> v i IN cr) /\
        (!i c. i IN J /\ c IN cr
               ==> price (add (add b c) (v i)) <= price (add b c) + d i)
        ==> price (add b (beal_cone_csum (cr,add,z) J v)) <=
            price b + sum J d`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `beal_cone_cmonoid (cr:M->bool,add,z)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(b:M) IN cr` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_cone_cmonoid]) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`J:K->bool`,`J:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_CSUM_CLAUSES; SUM_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `J:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(LABEL_TAC "hv") THEN DISCH_THEN(LABEL_TAC "hp") THEN
  SUBGOAL_THEN
   `(v:K->M) i IN cr /\ beal_cone_csum (cr,add,z) (J:K->bool) v IN cr`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_INSERT; BEAL_CONE_CSUM_IN]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`i:K`; `v:K->M`; `J:K->bool`] o CONJUNCT2 o
    MATCH_MP BEAL_CONE_CSUM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (CONJUNCT2 SUM_CLAUSES) th]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(add:M->M->M) b (add (v (i:K)) (beal_cone_csum (cr,add,z) J v)) =
    add (add b (beal_cone_csum (cr,add,z) J v)) (v i)`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  USE_THEN "hp" (MP_TAC o SPECL
   [`i:K`; `beal_cone_csum (cr:M->bool,add,z) (J:K->bool) v`]) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "ih" MP_TAC THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; REAL_ARITH_TAC]);;

let BEAL_CONE_PROOF_PRICE_FREE_SUM = prove
 (`!(cr:M->bool) add z (price:M->real) b (J:K->bool) v.
        beal_cone_cmonoid (cr,add,z) /\ b IN cr /\ FINITE J /\
        (!i. i IN J ==> v i IN cr) /\
        (!i c. i IN J /\ c IN cr
               ==> price (add (add b c) (v i)) <= price (add b c))
        ==> price (add b (beal_cone_csum (cr,add,z) J v)) <= price b`,
  ASM_SMT_TAC[BEAL_CONE_PROOF_PRICE_ADD_SUM; SUM_0; REAL_ADD_RID]);;

(* The two statements for the monoid of bodies on X (the form of every use)  *)
let BEAL_CONE_PROOF_PRICE_ADD_SUM_BODY = prove
 (`!(L:beal_pm) X (price:beal_body->real) b (J:K->bool) v d.
        beal_cone_price_model L /\ beal_cone_body L X b /\ FINITE J /\
        (!i. i IN J ==> beal_cone_body L X (v i)) /\
        (!i c. i IN J /\ beal_cone_body L X c
               ==> price (beal_cone_body_add L X
                            (beal_cone_body_add L X b c) (v i)) <=
                   price (beal_cone_body_add L X b c) + d i)
        ==> price (beal_cone_body_add L X b (beal_cone_body_sum L X J v)) <=
            price b + sum J d`,
  ASM_SMT_TAC[BEAL_CONE_PROOF_PRICE_ADD_SUM; beal_cone_body_monoid;
    BEAL_CONE_BODY_MONOID; beal_cone_body_sum]);;

let BEAL_CONE_PROOF_PRICE_FREE_SUM_BODY = prove
 (`!(L:beal_pm) X (price:beal_body->real) b (J:K->bool) v.
        beal_cone_price_model L /\ beal_cone_body L X b /\ FINITE J /\
        (!i. i IN J ==> beal_cone_body L X (v i)) /\
        (!i c. i IN J /\ beal_cone_body L X c
               ==> price (beal_cone_body_add L X
                            (beal_cone_body_add L X b c) (v i)) <=
                   price (beal_cone_body_add L X b c))
        ==> price (beal_cone_body_add L X b (beal_cone_body_sum L X J v)) <=
            price b`,
  ASM_SMT_TAC[BEAL_CONE_PROOF_PRICE_FREE_SUM; beal_cone_body_monoid;
    BEAL_CONE_BODY_MONOID; beal_cone_body_sum]);;

let BEAL_CONE_PROOF_TAPS_LE_SUM = prove
 (`!(L:beal_pm) X (f:idx->B) (J:C->bool) (g:C->idx->D) S.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\ FINITE S /\
        (!x y. x IN X /\ y IN X /\ (!i. i IN J ==> g i x = g i y)
               ==> f x = f y)
        ==> beal_cone_body_taps L X S f SUBSET
            beal_cone_body_sum L X J (\i. beal_cone_body_taps L X S (g i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_cone_body_taps;
    GSYM BEAL_CONE_BODY_VIEW_JOIN; RH_VIEW_REL_COPIES] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_VIEW_MONO THEN
  ASM_SIMP_TAC[RH_VIEW_REL_COPIES; RH_VIEW_REL_JOIN; RH_VIEW_LE_DEF] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates of a product presentation; the backs as a sum of taps.        *)
(* ------------------------------------------------------------------------- *)

(* The i-th coordinate of an assignment *)
let beal_cone_proof_coord = new_definition
 `beal_cone_proof_coord (R:beal_rows) (i:idx) (x:idx) =
    ixapp (beal_cone_rows_index R) (beal_cone_rows_equiv R x) i`;;

(* The coordinate as a function (the definition unfolded; the right-hand     *)
(* side is the term of beal_cone_rows_backs)                                 *)
let BEAL_CONE_PROOF_COORD = prove
 (`!R i. beal_cone_proof_coord R i =
         (\x. ixapp (beal_cone_rows_index R) (beal_cone_rows_equiv R x) i)`,
  REWRITE_TAC[FUN_EQ_THM; beal_cone_proof_coord]);;

(* The typing of the coordinate                                              *)
let BEAL_CONE_PROOF_COORD_IN = prove
 (`!R i x. beal_cone_rows R /\ i IN beal_cone_rows_index R /\
           x IN beal_cone_rows_carrier R
           ==> beal_cone_proof_coord R i x IN beal_cone_rows_alpha R i`,
  ASM_SMT_TAC[beal_cone_rows; beal_cone_proof_coord; BIJ; INJ;
    TR_BASIC_IXAPP_IN_IXPI]);;

let BEAL_CONE_PROOF_BACK_SUM = prove
 (`!(L:beal_pm) X R r.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X
        ==> beal_cone_body_view L X (beal_cone_rows_backs R r) =
            beal_cone_body_sum L X (beal_cone_rows_index R)
              (\i. beal_cone_body_taps L X
                     (beal_cone_proof_tail (beal_cone_rows_tag R i) r)
                     (beal_cone_proof_coord R i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CONE_ROWS_VIEW_BACKS] THEN
  MATCH_MP_TAC BEAL_CONE_PRICE_SUM_CONGR THEN
  ASM_SIMP_TAC[beal_cone_proof_tail; BEAL_CONE_PROOF_COORD;
    GSYM BEAL_CONE_BODY_MAP_TAPS; BEAL_CONE_SECTOR_REAR_FINITE;
    BEAL_CONE_BODY_TAPS_EQ_SUM; BEAL_CONE_BODY_SUM_MAP; BEAL_CONE_BODY_TAP;
    BEAL_CONE_BODY_MAP_TAP]);;

let BEAL_CONE_PROOF_HOLDS_BACK = prove
 (`!(L:beal_pm) X R r i.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        i IN beal_cone_rows_index R
        ==> beal_cone_proof_holds L X
              (beal_cone_body_view L X (beal_cone_rows_backs R r))
              (beal_cone_body_taps L X
                 (beal_cone_proof_tail (beal_cone_rows_tag R i) r)
                 (beal_cone_proof_coord R i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CONE_PROOF_BACK_SUM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_cone_rows]) THEN
  MATCH_MP_TAC BEAL_CONE_PROOF_HOLDS_IN_SUM THEN ASM_SMT_TAC[BEAL_CONE_BODY_TAPS;
    BEAL_CONE_PROOF_TAIL_FINITE; BEAL_CONE_PROOF_HOLDS_TAPS]);;

(* ------------------------------------------------------------------------- *)
(* Ordinary prices with backs.                                               *)
(* ------------------------------------------------------------------------- *)

(* Auxiliary lemma: the finite sum of pointwise sums of two families of      *)
(* bodies                                                                    *)
let BEAL_CONE_BACK_SUM_ADD = prove
 (`!(L:beal_pm) X (J:K->bool) u v.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J ==> beal_cone_body L X (u j) /\ beal_cone_body L X (v j))
        ==> beal_cone_body_sum L X J (\j. beal_cone_body_add L X (u j) (v j)) =
            beal_cone_body_add L X (beal_cone_body_sum L X J u)
                                   (beal_cone_body_sum L X J v)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_body_sum; beal_cone_body_monoid] THEN
  MATCH_MP_TAC BEAL_CONE_CSUM_ADD THEN
  ASM_SIMP_TAC[GSYM beal_cone_body_monoid; BEAL_CONE_BODY_MONOID;
               IN_ELIM_THM]);;

(* Exact price of full taps with backs *)
let BEAL_CONE_PROOF_ORD_BACKED_TAPS = prove
 (`!(L:beal_pm) X R S r.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\ FINITE S
        ==> beal_cone_body_ord L X
              (beal_cone_body_backed L X
                 (beal_cone_body_taps L X S (\x:idx. x)) R r) =
            sum (beal_cone_rows_index R)
              (\i. tr_tensor_flat_width
                     (S UNION beal_cone_proof_tail (beal_cone_rows_tag R i) r) *
                   lib_rlog(&(CARD(beal_cone_rows_alpha R i))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_cone_rows]) THEN
  SUBGOAL_THEN
   `!i. i IN beal_cone_rows_index R
        ==> FINITE(beal_cone_rows_alpha R i) /\
            ~(beal_cone_rows_alpha R i = {})`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_CONE_ROWS_ALPHA_FINITE; BEAL_CONE_ROWS_ALPHA_NONEMPTY];
    ALL_TAC] THEN
  ABBREV_TAC `J = beal_cone_rows_index R` THEN
  ABBREV_TAC `al = beal_cone_rows_alpha R` THEN
  ABBREV_TAC `eq = beal_cone_rows_equiv R` THEN
  SUBGOAL_THEN `FINITE(ixpi (J:idx->bool) al)` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_BASIC_FINITE_IXPI THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `BIJ (eq:idx->idx) X (ixpi (J:idx->bool) al) /\
    (!x. x IN X ==> eq x IN ixpi J al) /\
    (!x y. x IN X /\ y IN X /\ eq x = eq y ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_backed (L:beal_pm) X (beal_cone_body_taps L X S (\x:idx. x)) R r =
    beal_cone_body_sum L X (J:idx->bool)
      (\i. beal_cone_body_taps L X
             (S UNION beal_cone_proof_tail (beal_cone_rows_tag R i) r)
             (beal_cone_proof_coord R i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_cone_body_backed] THEN
    MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `S:real^2->bool`; `\x:idx. x`;
                   `J:idx->bool`; `\i:idx. beal_cone_proof_coord R i`]
      BEAL_CONE_PROOF_TAPS_SPLIT) THEN
    ASM_SMT_TAC[beal_cone_proof_coord; TR_BASIC_IXPI_EXT; BEAL_CONE_PROOF_BACK_SUM;
      BEAL_CONE_BACK_SUM_ADD; BEAL_CONE_BODY_TAPS; BEAL_CONE_PROOF_TAIL_FINITE;
      BEAL_CONE_PRICE_SUM_CONGR; BEAL_CONE_BODY_TAPS_UNION];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = \i:idx. beal_cone_body_taps (L:beal_pm) (al i)
            (S UNION beal_cone_proof_tail (beal_cone_rows_tag R i) r)
            (\x:idx. x)` THEN
  SUBGOAL_THEN
   `!i. i IN J
        ==> beal_cone_body (L:beal_pm) (al i) ((c:idx->beal_body) i) /\
            beal_cone_body_sep L (al i) (c i) /\
            beal_cone_body_ord L (al i) (c i) =
            tr_tensor_flat_width
              (S UNION beal_cone_proof_tail (beal_cone_rows_tag R i) r) *
            lib_rlog (&(CARD ((al:idx->idx->bool) i)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_UNION; BEAL_CONE_PROOF_TAIL_FINITE; BEAL_CONE_PROOF_TAIL_NE;
     BEAL_CONE_BODY_TAPS; BEAL_CONE_BODY_SEP_TAPS;
     BEAL_CONE_PROOF_ORD_TAPS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN J
        ==> beal_cone_body (L:beal_pm) (ixpi J al)
              (beal_cone_body_comap L (al i) (ixpi (J:idx->bool) al)
                 ((c:idx->beal_body) i) (\x. ixapp J x i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP; TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_sum (L:beal_pm) X (J:idx->bool)
      (\i. beal_cone_body_taps L X
             (S UNION beal_cone_proof_tail (beal_cone_rows_tag R i) r)
             (beal_cone_proof_coord R i)) =
    beal_cone_body_comap L (ixpi J al) X
      (beal_cone_body_sum L (ixpi J al) J
         (\i. beal_cone_body_comap L (al i) (ixpi J al) ((c:idx->beal_body) i)
                (\x. ixapp J x i)))
      eq`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_SUM] THEN
    MATCH_MP_TAC BEAL_CONE_PRICE_SUM_CONGR THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_COMAP; TR_BASIC_IXAPP_IN_IXPI] THEN
    EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_TAPS; FINITE_UNION;
      BEAL_CONE_PROOF_TAIL_FINITE; TR_BASIC_IXAPP_IN_IXPI;
      BEAL_CONE_PROOF_COORD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_ORD_EQUIV; BEAL_CONE_BODY_SUM;
    BEAL_CONE_PROOF_ORD_PI]);;

let BEAL_CONE_PROOF_ORD_STD = prove
 (`!(L:beal_pm) X R r.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\ &0 <= r
        ==> beal_cone_body_ord L X
              (beal_cone_body_backed L X
                 (beal_cone_body_tap L X (vec 0) (\x:idx. x)) R r) =
            r * beal_cone_rows_base R`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM BEAL_CONE_BODY_TAPS_SINGLETON;
    BEAL_CONE_PROOF_ORD_BACKED_TAPS; FINITE_SING; beal_cone_rows_base;
    GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SET_RULE `{a:real^2} UNION s = a INSERT s`;
    BEAL_CONE_PROOF_WIDTH_ZERO_TAIL] THEN REAL_ARITH_TAC);;

(* A typed rear tap is free with backs, retaining this freedom under         *)
(* arbitrary assignment change and additions                                 *)
let BEAL_CONE_PROOF_FREE_REAR = prove
 (`!(L:beal_pm) X Y b R r f si (g:idx->B).
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\ FINITE Y /\
        beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = Y /\
        (!x. x IN X ==> f x IN Y) /\
        &0 <= r /\ beal_cone_body_sep L X b /\
        beal_cone_proof_holds L X b
          (beal_cone_body_comap L Y X
             (beal_cone_body_view L Y (beal_cone_rows_backs R r)) f) /\
        beal_cone_env_typed (beal_cone_rows_env R) si g
        ==> beal_cone_body_ord L X
              (beal_cone_body_add L X b
                 (beal_cone_body_taps L X (beal_cone_proof_tail si r)
                    (\x. g (f x)))) <=
            beal_cone_body_ord L X b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(beal_cone_rows_index R)` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_cone_rows]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {i | i IN beal_cone_rows_index R /\
                beal_cone_sector_le (beal_cone_rows_tag R i) si}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  ABBREV_TAC
   `J' = {i | i IN beal_cone_rows_index R /\
              beal_cone_sector_le (beal_cone_rows_tag R i) si}` THEN
  SUBGOAL_THEN
   `!i. i IN J' <=>
        i IN beal_cone_rows_index R /\
        beal_cone_sector_le (beal_cone_rows_tag R i) si`
  ASSUME_TAC THENL [EXPAND_TAC "J'" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `v = \i:idx. beal_cone_body_taps (L:beal_pm) X (beal_cone_proof_tail si r)
                  (\x. beal_cone_proof_coord R i (f x))` THEN
  SUBGOAL_THEN
   `beal_cone_body_taps (L:beal_pm) X (beal_cone_proof_tail si r)
      (\x. (g:idx->B) (f x)) SUBSET
    beal_cone_body_sum L X (J':idx->bool) v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `\x:idx. (g:idx->B) (f x)`;
                   `J':idx->bool`;
                   `\(i:idx) (x:idx). beal_cone_proof_coord R i (f x)`;
                   `beal_cone_proof_tail si r`] BEAL_CONE_PROOF_TAPS_LE_SUM) THEN
    ASM_REWRITE_TAC[BEAL_CONE_PROOF_TAIL_FINITE] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `beal_cone_env_typed (beal_cone_rows_env R) si (g:idx->B)` THEN
    ASM_SIMP_TAC[beal_cone_env_typed; BEAL_CONE_ROWS_ENV] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[beal_cone_rows_rel; GSYM beal_cone_proof_coord];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. beal_cone_body (L:beal_pm) X ((v:idx->beal_body) i)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS; BEAL_CONE_PROOF_TAIL_FINITE];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `beal_cone_body_ord (L:beal_pm) X (beal_cone_body_add L X b
    (beal_cone_body_sum L X (J':idx->bool) v))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PROOF_ORD_MONO; BEAL_CONE_BODY_ADD;
     BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_SEPARATION_ADD_MONO_RIGHT;
       BEAL_CONE_BODY_TAPS; BEAL_CONE_PROOF_TAIL_FINITE; BEAL_CONE_BODY_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_PROOF_PRICE_FREE_SUM_BODY THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXPAND_TAC "v" THEN
  SUBGOAL_THEN
   `beal_cone_proof_holds (L:beal_pm) X (beal_cone_body_add L X b c)
      (beal_cone_body_taps L X
         (beal_cone_proof_tail (beal_cone_rows_tag R i) r)
         (\x. beal_cone_proof_coord R i (f x)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_PROOF_HOLDS_RIGHT THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS; BEAL_CONE_PROOF_TAIL_FINITE] THEN
    MATCH_MP_TAC BEAL_CONE_PROOF_HOLDS_TRANS THEN
    EXISTS_TAC
     `beal_cone_body_comap (L:beal_pm) Y X
        (beal_cone_body_view L Y (beal_cone_rows_backs R r)) f` THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS; BEAL_CONE_PROOF_TAIL_FINITE;
                 BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_VIEW; BEAL_CONE_ROWS_BACKS] THEN
    MP_TAC(ISPECL [`L:beal_pm`; `Y:idx->bool`; `X:idx->bool`;
       `beal_cone_body_view (L:beal_pm) Y (beal_cone_rows_backs R r)`;
       `beal_cone_body_taps (L:beal_pm) Y
          (beal_cone_proof_tail (beal_cone_rows_tag R i) r)
          (beal_cone_proof_coord R i)`;
       `f:idx->idx`] BEAL_CONE_PROOF_HOLDS_COMAP) THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS; BEAL_CONE_PROOF_TAIL_FINITE;
                 BEAL_CONE_PROOF_HOLDS_BACK; BEAL_CONE_BODY_COMAP_TAPS;
                   BEAL_CONE_BODY_VIEW; BEAL_CONE_ROWS_BACKS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`;
     `beal_cone_body_add (L:beal_pm) X b c`;
     `\x:idx. beal_cone_proof_coord R i (f x)`;
     `beal_cone_proof_tail (beal_cone_rows_tag R i) r`;
     `beal_cone_proof_tail si r`] BEAL_CONE_PROOF_ORD_TAPS_IMAGE) THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_PROOF_TAIL_FINITE;
    BEAL_CONE_PROOF_TAIL_NE; BEAL_CONE_BODY_SEP_ADD_RIGHT;
    BEAL_CONE_PROOF_WIDTH_TAIL_UNION]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphic presentations.                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_PROOF_LE_ISO = prove
 (`!(L:beal_pm) X Y R R' e b r.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\ FINITE Y /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_rows R' /\ beal_cone_rows_carrier R' = Y /\
        beal_cone_body L Y b /\
        beal_cone_env_is_iso (beal_cone_rows_env R) (beal_cone_rows_env R') e /\
        &0 <= r
        ==> beal_cone_body_ord L Y (beal_cone_body_backed L Y b R' r) <=
            beal_cone_body_ord L X
              (beal_cone_body_backed L X (beal_cone_body_comap L Y X b e) R r)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_cone_env_is_iso]) THEN
  ASM_SIMP_TAC[BEAL_CONE_ROWS_ENV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iso")) THEN
  SUBGOAL_THEN
   `(!x. x IN X ==> (e:idx->idx) x IN Y) /\
    (!x y. x IN X /\ y IN X /\ e x = e y ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(beal_cone_rows_index R) /\ FINITE(beal_cone_rows_index R')`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[beal_cone_rows]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body (L:beal_pm) X (beal_cone_body_comap L Y X b e) /\
    beal_cone_body L X (beal_cone_body_view L X (beal_cone_rows_backs R r)) /\
    beal_cone_body L Y (beal_cone_body_view L Y (beal_cone_rows_backs R' r))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_VIEW; BEAL_CONE_ROWS_BACKS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `Y:idx->bool`; `X:idx->bool`;
     `beal_cone_body_view (L:beal_pm) Y (beal_cone_rows_backs R' r)`;
     `e:idx->idx`] BEAL_CONE_BODY_COMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `c = beal_cone_body_backed (L:beal_pm) X (beal_cone_body_comap L Y X b e) R r` THEN
  SUBGOAL_THEN
   `beal_cone_body (L:beal_pm) X c /\ beal_cone_body_sep L X c /\
    beal_cone_body L Y (beal_cone_body_backed L Y b R' r) /\
    beal_cone_body_sep L Y (beal_cone_body_backed L Y b R' r)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_BACKED; BEAL_CONE_BODY_SEP_BACKED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_CONE_PROOF_ORD_EQUIV] THEN
  TRANS_TAC REAL_LE_TRANS `beal_cone_body_ord (L:beal_pm) X (beal_cone_body_add L X c
    (beal_cone_body_comap L Y X (beal_cone_body_view L Y (beal_cone_rows_backs R' r))
    e))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PROOF_ORD_MONO; BEAL_CONE_BODY_ADD;
     BEAL_CONE_BODY_SEP_COMAP; beal_cone_body_backed; BEAL_CONE_BODY_COMAP_ADD;
     BEAL_CONE_BODY_ADD_MONO; BEAL_CONE_BODY_LE_ADD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_BACK_SUM; BEAL_CONE_BODY_COMAP_SUM;
    BEAL_CONE_BODY_TAPS; BEAL_CONE_PROOF_TAIL_FINITE;
    BEAL_CONE_BODY_COMAP_TAPS] THEN
  MATCH_MP_TAC BEAL_CONE_PROOF_PRICE_FREE_SUM_BODY THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS; BEAL_CONE_PROOF_TAIL_FINITE] THEN
  MAP_EVERY X_GEN_TAC [`i:idx`; `s:beal_body`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `X:idx->bool`;
     `beal_cone_body_add (L:beal_pm) X c s`; `R:beal_rows`; `r:real`;
     `\x:idx. x`; `beal_cone_rows_tag R' i`;
     `\x:idx. beal_cone_proof_coord R' i (e x)`] BEAL_CONE_PROOF_FREE_REAR) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_SEP_ADD_RIGHT;
               BEAL_CONE_BODY_COMAP_ID] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PROOF_HOLDS_RIGHT; beal_cone_body_backed;
     BEAL_CONE_PROOF_HOLDS_LEFT; BEAL_CONE_PROOF_HOLDS_VIEW; BEAL_CONE_ROWS_BACKS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_cone_env_typed; BEAL_CONE_ROWS_ENV] THEN
  ASM_SMT_TAC[beal_cone_rows_rel; beal_cone_proof_coord; beal_cone_sector_le]);;

let BEAL_CONE_PROOF_ORD_ISO = prove
 (`!(L:beal_pm) X Y R R' e b r.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE Y /\ ~(Y = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_rows R' /\ beal_cone_rows_carrier R' = Y /\
        beal_cone_body L Y b /\
        beal_cone_env_is_iso (beal_cone_rows_env R) (beal_cone_rows_env R') e /\
        &0 <= r
        ==> beal_cone_body_ord L X
              (beal_cone_body_backed L X (beal_cone_body_comap L Y X b e) R r) =
            beal_cone_body_ord L Y (beal_cone_body_backed L Y b R' r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC BEAL_CONE_PROOF_LE_ISO THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `?e':idx->idx. (!x. x IN X ==> e' ((e:idx->idx) x) = x) /\
                  (!y. y IN Y ==> e' y IN X /\ e (e' y) = y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ; SURJ; beal_cone_env_is_iso; BEAL_CONE_ROWS_ENV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `Y:idx->bool`; `X:idx->bool`; `R':beal_rows`;
                 `R:beal_rows`; `e':idx->idx`;
                 `beal_cone_body_comap (L:beal_pm) Y X b e`; `r:real`]
     BEAL_CONE_PROOF_LE_ISO) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP; BEAL_CONE_ENV_IS_ISO_SYMM; BEAL_CONE_ROWS_ENV;
      BIJ; INJ; beal_cone_env_is_iso];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_COMAP; BEAL_CONE_BODY_COMAP_CONGR;
    BEAL_CONE_BODY_COMAP_ID; BIJ; INJ; beal_cone_env_is_iso; BEAL_CONE_ROWS_ENV]);;

(* The stage at scale r *)
let beal_cone_proof_stage = new_definition
 `beal_cone_proof_stage (L:beal_pm) (X:idx->bool) (b:beal_body)
                        (R:beal_rows) (r:real) =
    beal_cone_body_ord L X (beal_cone_body_backed L X b R r) -
    r * beal_cone_rows_base R`;;

(* The stage as a function of the scale (the definition unfolded; the        *)
(* right-hand side is the function of the law BEAL_CONE_COSTS_TENDSTO_COST)  *)
let BEAL_CONE_PROOF_STAGE = prove
 (`!(L:beal_pm) X b R.
        beal_cone_proof_stage L X b R =
        (\r. beal_cone_body_ord L X (beal_cone_body_backed L X b R r) -
             r * beal_cone_rows_base R)`,
  REWRITE_TAC[FUN_EQ_THM; beal_cone_proof_stage]);;

let BEAL_CONE_PROOF_STAGE_ISO = prove
 (`!(L:beal_pm) X Y R R' e b r.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE Y /\ ~(Y = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_rows R' /\ beal_cone_rows_carrier R' = Y /\
        beal_cone_body L Y b /\
        beal_cone_env_is_iso (beal_cone_rows_env R) (beal_cone_rows_env R') e /\
        &0 <= r
        ==> beal_cone_proof_stage L X (beal_cone_body_comap L Y X b e) R r =
            beal_cone_proof_stage L Y b R' r`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_cone_proof_stage;
    BEAL_CONE_PROOF_ORD_ISO] THEN AP_TERM_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_PROOF_ORD_STD) THEN
  MP_TAC(ISPECL [`L:beal_pm`; `Y:idx->bool`; `R':beal_rows`; `r:real`]
    BEAL_CONE_PROOF_ORD_STD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MP_TAC(INST
   [`beal_cone_body_tap (L:beal_pm) Y (vec 0) (\x:idx. x)`,`b:beal_body`]
   (SPEC_ALL BEAL_CONE_PROOF_ORD_ISO)) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_TAP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[beal_cone_env_is_iso; BEAL_CONE_ROWS_ENV; BIJ; INJ;
    BEAL_CONE_BODY_COMAP_TAP; BEAL_CONE_BODY_TAP_CONGR]);;

type_invention_error := false;;
