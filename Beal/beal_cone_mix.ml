(* ========================================================================= *)
(* Mixing. The extra ordinary price of a tap on a first body is bounded by   *)
(* the price of shearing a second body (which holds a tap of its own         *)
(* assignment) and tapping the second coordinate (BEAL_CONE_PROOF_MIXING);   *)
(* by induction on the sites, adding copies of a held tap costs at most the  *)
(* increase of the flat width times the log of the size of the alphabet      *)
(* (BEAL_CONE_PROOF_ORD_TAPS_LE, _ORD_TAPS_IMAGE).                           *)
(*                                                                           *)
(*   beal_cone_proof_mixed L X Y G b c f p   the mixed body: a body on       *)
(*                                     ixprod X Y (BEAL_CONE_PROOF_MIXED),   *)
(*                                     for b on X, c on Y, G the group       *)
(*                                     structure of Y, f : X -> Y            *)
(* This file uses no law of Beal/beal_cone.ml.                               *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone.ml).                                     *)
(* - The group structure of the finite set Y is G:(idx)group with            *)
(*   abelian_group G /\ group_carrier G = Y (Y a finite set of idx; it is    *)
(*   nonempty); the difference is group_div G (ixsnd x) (f (ixfst x)) and    *)
(*   the sum is group_mul G (f (ixfst x)) (ixsnd x); f : X -> Y is f with    *)
(*   !x. x IN X ==> f x IN Y. The group is an argument of                    *)
(*   beal_cone_proof_mixed after the carriers.                               *)
(* - The product of X and Y with its projections is ixprod X Y, ixfst,       *)
(*   ixsnd; the identity is \x:idx. x.                                       *)
(* - b holds c is beal_cone_proof_holds L X b c; the flat width is           *)
(*   tr_tensor_flat_width; the sets of sites are S, tt; the log of the size  *)
(*   of the alphabet is lib_rlog(&(CARD Y)).                                 *)
(* - BEAL_CONE_PROOF_ORD_TAPS_LE: the alphabet is a finite set Y of any type *)
(*   B with f x IN Y for x in X (for a larger set the bound is weaker: the   *)
(*   width increment is nonnegative). BEAL_CONE_PROOF_ORD_TAPS_IMAGE has     *)
(*   CARD (IMAGE f X); it is the instance Y = IMAGE f X of                   *)
(*   BEAL_CONE_PROOF_ORD_TAPS_LE and is proved from it.                      *)
(* - BEAL_CONE_PROOF_ORD_TAP_GROUP, _ORD_TAPS_LE: Y is not assumed nonempty  *)
(*   separately (it contains f x for x in the nonempty X).                   *)
(* Inputs: Beal/beal_cone_wire.ml (BEAL_CONE_PROOF_FRAME_TAP; through it     *)
(* Beal/beal_cone_ordinary.ml: BEAL_CONE_PROOF_ORD_PROD, _ORD_SHIFT,         *)
(* _ORD_EQUIV, _ORD_MONO, _ORD_TAPS); Beal/beal_cone_hold.ml                 *)
(* (beal_cone_proof_holds and its calculus, BEAL_CONE_PROOF_HOLDS_SWAP,      *)
(* BEAL_CONE_PROOF_TAPS_INSERT); Beal/beal_cone_slide.ml                     *)
(* (BEAL_CONE_PROOF_SLIDE_ORD); Beal/beal_lib_ix.ml (beal_ix_code,           *)
(* beal_ix_group: the alphabet of BEAL_CONE_PROOF_ORD_TAPS_LE recoded into   *)
(* idx, with a cyclic group structure).                                      *)
(* Proofs. BEAL_CONE_PROOF_TWO_ANCHORS is BEAL_CONE_PROOF_SLIDE_ORD for the  *)
(* slide that moves the second body along a line.                            *)
(* BEAL_CONE_PROOF_ONE_ANCHOR: for every r > 1 the second anchor at          *)
(* p - r % (p - a) costs at most (r - 1) * dist(a,p) * log(card Y) by        *)
(* BEAL_CONE_PROOF_FRAME_TAP, and a real number below m + (r - 1) * k for    *)
(* all r > 1 is below m (BEAL_CONE_MIX_LIMIT_LEMMA). BEAL_CONE_PROOF_MIXING  *)
(* changes the assignment by the shear bijection (BEAL_CONE_MIX_SHEAR_BIJ,   *)
(* BEAL_CONE_PROOF_ORD_EQUIV). BEAL_CONE_PROOF_ORD_TAPS_LE is proved first   *)
(* for an alphabet of idx with an abelian group                              *)
(* (BEAL_CONE_MIX_ORD_TAPS_LE_GROUP, an induction on the finite set tt) and  *)
(* then for a finite set Y of any type by recoding f along beal_ix_code Y    *)
(* into the carrier of the copy on idx of integer_mod_group (CARD Y)         *)
(* (BEAL_CONE_MIX_ALPHABET_GROUP), with BEAL_CONE_PROOF_TAPS_CONGR (so the   *)
(* bound has CARD Y itself, no monotonicity of the width is needed).         *)
(* Lemmas with the prefix BEAL_CONE_MIX_: _LIMIT_LEMMA, _MIXED_ADD (the sum  *)
(* of mixed b c f p and the pullback of v along ixsnd is mixed b (c + v) f   *)
(* p), _GROUP_LEMMA, _SHEAR_BIJ (the shear of the product is a bijection),   *)
(* _ORD_TAPS_LE_GROUP, _ALPHABET_GROUP (a finite nonempty set of any type    *)
(* injects into the carrier of an abelian group on idx of the same size).    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_wire.ml";;
needs "Beal/beal_cone_hold.ml";;
needs "Beal/beal_cone_slide.ml";;
needs "Beal/beal_lib_ix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The mixed body (Y the carrier of a finite abelian group G).               *)
(* ------------------------------------------------------------------------- *)

let beal_cone_proof_mixed = new_definition
 `beal_cone_proof_mixed (L:beal_pm) (X:idx->bool) (Y:idx->bool)
                        (G:(idx)group) (b:beal_body) (c:beal_body)
                        (f:idx->idx) (p:real^2) =
    beal_cone_body_add L (ixprod X Y)
      (beal_cone_body_add L (ixprod X Y)
         (beal_cone_body_comap L X (ixprod X Y) b ixfst)
         (beal_cone_body_comap L Y (ixprod X Y) c ixsnd))
      (beal_cone_body_tap L (ixprod X Y) p
         (\x. group_div G (ixsnd x) (f (ixfst x))))`;;

(* The mixed body is a body on the product                                   *)
let BEAL_CONE_PROOF_MIXED = prove
 (`!(L:beal_pm) X Y G b c f p.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        beal_cone_body L X b /\ beal_cone_body L Y c
        ==> beal_cone_body L (ixprod X Y)
              (beal_cone_proof_mixed L X Y G b c f p)`,
  ASM_SMT_TAC[beal_cone_proof_mixed; BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_COMAP;
    TR_BASIC_IXPROD_FST_SND; BEAL_CONE_BODY_TAP; TR_BASIC_FINITE_IXPROD]);;

(* When the second body is shifted so its assignment tap ends at p, we can   *)
(* unravel the mixed price as an independent product                         *)
let BEAL_CONE_PROOF_ANCHOR = prove
 (`!(L:beal_pm) X Y G b c a f p z.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\ FINITE Y /\
        abelian_group G /\ group_carrier G = Y /\
        beal_cone_body L X b /\ beal_cone_body L Y c /\
        (!x. x IN X ==> f x IN Y) /\
        beal_cone_body_sep L X b /\
        beal_cone_proof_holds L Y c (beal_cone_body_tap L Y a (\x:idx. x)) /\
        a + z = p
        ==> beal_cone_body_ord L (ixprod X Y)
              (beal_cone_proof_mixed L X Y G b
                 (beal_cone_body_shift L Y c z) f p) =
            beal_cone_body_ord L X
              (beal_cone_body_add L X b (beal_cone_body_tap L X p f)) +
            beal_cone_body_ord L Y c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_SEPARATION_IXPROD) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `c' = beal_cone_body_shift (L:beal_pm) Y c z` THEN
  SUBGOAL_THEN `beal_cone_body (L:beal_pm) Y c'` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cone_body_shift; BEAL_CONE_BODY_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_proof_holds (L:beal_pm) Y c'
      (beal_cone_body_tap L Y p (\x:idx. x))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PROOF_HOLDS_SHIFT; BEAL_CONE_BODY_TAP;
     BEAL_CONE_BODY_SHIFT_TAP];
    ALL_TAC] THEN
  MP_TAC(INST [`c':beal_body`,`c:beal_body`]
    (SPEC_ALL BEAL_CONE_SEPARATION_PROD_BODIES)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cone_proof_holds (L:beal_pm) (ixprod X Y)
      (beal_cone_body_add L (ixprod X Y)
         (beal_cone_body_comap L X (ixprod X Y) b ixfst)
         (beal_cone_body_comap L Y (ixprod X Y) c' ixsnd))
      (beal_cone_body_tap L (ixprod X Y) p ixsnd)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_PROOF_HOLDS_LEFT THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAP] THEN
    MP_TAC(ISPECL [`L:beal_pm`; `Y:idx->bool`; `ixprod (X:idx->bool) Y`;
                   `c':beal_body`;
                   `beal_cone_body_tap (L:beal_pm) Y p (\x:idx. x)`;
                   `ixsnd`] BEAL_CONE_PROOF_HOLDS_COMAP) THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_COMAP_TAP; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cone_proof_mixed] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `ixprod (X:idx->bool) Y`;
     `beal_cone_body_add (L:beal_pm) (ixprod X Y)
         (beal_cone_body_comap L X (ixprod X Y) b ixfst)
         (beal_cone_body_comap L Y (ixprod X Y) c' ixsnd)`;
     `p:real^2`; `ixsnd`;
     `\x:idx. group_div (G:(idx)group) (ixsnd x) (f (ixfst x))`;
     `\x:idx. (f:idx->idx) (ixfst x)`] BEAL_CONE_PROOF_HOLDS_SWAP_TAP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_ADD; group_div; GROUP_MUL_LCANCEL; GROUP_INV;
     GROUP_INV_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_SEPARATION_ADD_RCOMM; BEAL_CONE_BODY_TAP;
    BEAL_CONE_BODY_COMAP_TAP; BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_PROOF_ORD_PROD;
    BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_PROOF_HOLDS_SEP;
    BEAL_CONE_BODY_SEP_TAP; BEAL_CONE_PROOF_ORD_SHIFT]);;

(* With two anchors beyond the shifted coincidence along a line (one exactly *)
(* at the interpolation), convexity forces a lower bound                     *)
let BEAL_CONE_PROOF_TWO_ANCHORS = prove
 (`!(L:beal_pm) X Y G b c a f p r.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\ FINITE Y /\
        abelian_group G /\ group_carrier G = Y /\
        beal_cone_body L X b /\ beal_cone_body L Y c /\
        (!x. x IN X ==> f x IN Y) /\
        beal_cone_body_sep L X b /\
        beal_cone_proof_holds L Y c (beal_cone_body_tap L Y a (\x:idx. x)) /\
        &1 < r /\
        beal_cone_proof_holds L Y c
          (beal_cone_body_tap L Y (p - r % (p - a)) (\x:idx. x))
        ==> beal_cone_body_ord L X
              (beal_cone_body_add L X b (beal_cone_body_tap L X p f)) +
            beal_cone_body_ord L Y c <=
            beal_cone_body_ord L (ixprod X Y)
              (beal_cone_proof_mixed L X Y G b c f p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_SEPARATION_IXPROD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `t = inv r` THEN
  ABBREV_TAC `z:real^2 = r % (p - a)` THEN
  SUBGOAL_THEN `&0 < t /\ t < &1 /\ t * r = &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV; REAL_INV_LT_1; REAL_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_slide (L:beal_pm) t Y c (beal_cone_body_shift L Y c z)
       (beal_cone_body_shift L Y c (p - a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:beal_pm`; `t:real`; `Y:idx->bool`; `c:beal_body`;
                   `c:beal_body`; `c:beal_body`; `vec 0:real^2`; `z:real^2`]
       BEAL_CONE_BODY_SLIDE_SHIFT) THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_SLIDE_REFL; BEAL_CONE_BODY_SHIFT_ZERO] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "z" THEN
    ASM_REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_LID; VECTOR_MUL_ASSOC;
                    VECTOR_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_slide (L:beal_pm) t (ixprod X Y)
      (beal_cone_proof_mixed L X Y G b c f p)
      (beal_cone_proof_mixed L X Y G b (beal_cone_body_shift L Y c z) f p)
      (beal_cone_proof_mixed L X Y G b (beal_cone_body_shift L Y c (p - a)) f p)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cone_proof_mixed; BEAL_CONE_BODY_SLIDE_ADD;
     BEAL_CONE_BODY_SLIDE_REFL; BEAL_CONE_BODY_SLIDE_COMAP;
     BEAL_CONE_BODY_TAP];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] (ONCE_REWRITE_RULE
    [TAUT `a /\ b /\ c /\ d /\ e <=> c /\ a /\ b /\ d /\ e`]
    BEAL_CONE_PROOF_SLIDE_ORD))) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MAP_EVERY (fun i -> MP_TAC(INST i (SPEC_ALL BEAL_CONE_PROOF_ANCHOR)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC)
   [[`p - a:real^2`,`z:real^2`]; [`p - z:real^2`,`a:real^2`]] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
  ASM_SMT_TAC[]);;

let BEAL_CONE_MIX_LIMIT_LEMMA = prove
 (`!v m k. (!r. &1 < r ==> v <= m + (r - &1) * k) ==> v <= m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIB_PF_LE_EPS_MUL THEN
  EXISTS_TAC `abs k` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&1 + e`) THEN
  MP_TAC(SPECL [`e:real`; `k:real`; `abs k`] REAL_LE_LMUL) THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_CONE_MIX_MIXED_ADD = prove
 (`!(L:beal_pm) X Y G b c v f p.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        beal_cone_body L X b /\ beal_cone_body L Y c /\ beal_cone_body L Y v
        ==> beal_cone_body_add L (ixprod X Y)
              (beal_cone_proof_mixed L X Y G b c f p)
              (beal_cone_body_comap L Y (ixprod X Y) v ixsnd) =
            beal_cone_proof_mixed L X Y G b (beal_cone_body_add L Y c v) f p`,
  ASM_SMT_TAC[beal_cone_proof_mixed; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_FST_SND;
    BEAL_CONE_BODY_COMAP; BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_SEPARATION_ADD_RCOMM;
    BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_ADD_ASSOC]);;

(* Supply a nearby second anchor at arbitrarily low cost                     *)
let BEAL_CONE_PROOF_ONE_ANCHOR = prove
 (`!(L:beal_pm) X Y G b c a f p.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\ FINITE Y /\
        abelian_group G /\ group_carrier G = Y /\
        beal_cone_body L X b /\ beal_cone_body L Y c /\
        (!x. x IN X ==> f x IN Y) /\
        beal_cone_body_sep L X b /\
        beal_cone_proof_holds L Y c (beal_cone_body_tap L Y a (\x:idx. x))
        ==> beal_cone_body_ord L X
              (beal_cone_body_add L X b (beal_cone_body_tap L X p f)) +
            beal_cone_body_ord L Y c <=
            beal_cone_body_ord L (ixprod X Y)
              (beal_cone_proof_mixed L X Y G b c f p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CONE_MIX_LIMIT_LEMMA THEN
  EXISTS_TAC `dist(a:real^2,p) * lib_rlog(&(CARD (Y:idx->bool)))` THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `dist(a:real^2,p - r % (p - a)) = (r - &1) * dist(a,p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[dist; VECTOR_ARITH `a - (p - r % (p - a)):real^2 = (r - &1) % (p -
      a)`; NORM_MUL; NORM_SUB] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `q:real^2 = p - r % (p - a)` THEN
  ABBREV_TAC `d = beal_cone_body_tap (L:beal_pm) Y q (\x:idx. x)` THEN
  ABBREV_TAC `ta = beal_cone_body_tap (L:beal_pm) Y a (\x:idx. x)` THEN
  SUBGOAL_THEN
   `beal_cone_body (L:beal_pm) Y d /\ beal_cone_body L Y ta /\
    beal_cone_body_sep L Y ta /\ beal_cone_proof_holds L Y d d`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_SEP_TAP;
     BEAL_CONE_PROOF_HOLDS_TAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `Y:idx->bool`; `c:beal_body`;
     `beal_cone_body_add (L:beal_pm) Y c d`] BEAL_CONE_PROOF_ORD_MONO) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_LE_ADD; BEAL_CONE_BODY_ADD;
    BEAL_CONE_PROOF_HOLDS_SEP] THEN DISCH_TAC THEN
  MP_TAC(INST [`beal_cone_body_add (L:beal_pm) Y c d`,`c:beal_body`]
    (SPEC_ALL BEAL_CONE_PROOF_TWO_ANCHORS)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PROOF_HOLDS_RIGHT; BEAL_CONE_PROOF_HOLDS_LEFT;
      BEAL_CONE_BODY_ADD];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `Y:idx->bool`; `Y:idx->bool`; `\x:idx. x`;
                 `a:real^2`; `q:real^2`] BEAL_CONE_PROOF_FRAME_TAP) THEN
  ASM_SMT_TAC[beal_cone_body_frame_le; beal_cone_proof_mixed;
    BEAL_CONE_BODY_SEP_ADD_RIGHT; BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_SEP_PROD;
    BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_COMAP; BEAL_CONE_MIX_MIXED_ADD;
    BEAL_CONE_PROOF_HOLDS_EQ; BEAL_CONE_PROOF_HOLDS_SEP; TR_BASIC_IXPROD_EQ_EMPTY;
      GROUP_CARRIER_NONEMPTY; BEAL_CONE_SEPARATION_IXPROD]);;

let BEAL_CONE_MIX_GROUP_LEMMA = prove
 (`!(G:(idx)group) u v.
        abelian_group G /\ u IN group_carrier G /\ v IN group_carrier G
        ==> group_div G (group_mul G u v) u = v /\
            group_mul G u (group_div G v u) = v`,
  ASM_SMT_TAC[abelian_group; group_div; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
    GROUP_MUL_RID]);;

let BEAL_CONE_MIX_SHEAR_BIJ = prove
 (`!(G:(idx)group) X Y f.
        abelian_group G /\ group_carrier G = Y /\ (!x. x IN X ==> f x IN Y)
        ==> BIJ (\z. ixpair (ixfst z) (group_mul G (f (ixfst z)) (ixsnd z)))
                (ixprod X Y) (ixprod X Y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[BIJ; INJ; SURJ; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR;
    TR_BASIC_IXPROD_FST_SND; GROUP_MUL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL_LCANCEL; TR_BASIC_IXPROD_FST_SND];
    ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR; BEAL_CONE_MIX_GROUP_LEMMA;
      GROUP_DIV; TR_BASIC_IXPROD_FST_SND]]);;

(* Mixing: extra tap cost on the first body is bounded by the cost of        *)
(* shearing a second body and tapping the second coordinate                  *)
let BEAL_CONE_PROOF_MIXING = prove
 (`!(L:beal_pm) X Y G b c a f p.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\ FINITE Y /\
        abelian_group G /\ group_carrier G = Y /\
        beal_cone_body L X b /\ beal_cone_body L Y c /\
        (!x. x IN X ==> f x IN Y) /\
        beal_cone_body_sep L X b /\
        beal_cone_proof_holds L Y c (beal_cone_body_tap L Y a (\x:idx. x))
        ==> beal_cone_body_ord L X
              (beal_cone_body_add L X b (beal_cone_body_tap L X p f)) +
            beal_cone_body_ord L Y c <=
            beal_cone_body_ord L (ixprod X Y)
              (beal_cone_body_add L (ixprod X Y)
                 (beal_cone_body_add L (ixprod X Y)
                    (beal_cone_body_comap L X (ixprod X Y) b ixfst)
                    (beal_cone_body_comap L Y (ixprod X Y) c
                       (\x. group_mul G (f (ixfst x)) (ixsnd x))))
                 (beal_cone_body_tap L (ixprod X Y) p ixsnd))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CONE_PROOF_ONE_ANCHOR) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `m = m' ==> v <= m ==> v <= m'`) THEN
  MP_TAC(SPEC_ALL BEAL_CONE_MIX_SHEAR_BIJ) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `e = \z:idx. ixpair (ixfst z)
                  (group_mul (G:(idx)group) (f (ixfst z)) (ixsnd z))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!z. z IN ixprod X Y ==> (e:idx->idx) z IN ixprod X Y`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
    SIMP_TAC[INJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `ixprod (X:idx->bool) Y`;
                 `ixprod (X:idx->bool) Y`;
                 `beal_cone_proof_mixed (L:beal_pm) X Y G b c f p`;
                 `e:idx->idx`] BEAL_CONE_PROOF_ORD_EQUIV) THEN
  ASM_SIMP_TAC[BEAL_CONE_PROOF_MIXED; BEAL_CONE_SEPARATION_IXPROD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[beal_cone_proof_mixed; BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_ADD;
    BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_COMAP_COMAP; BEAL_CONE_BODY_COMAP_TAP;
    BEAL_CONE_SEPARATION_PROD_BODIES; BEAL_CONE_SEPARATION_IXPROD] THEN
  EXPAND_TAC "e" THEN REWRITE_TAC[TR_BASIC_IXPAIR; ETA_AX] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[BEAL_CONE_BODY_TAP_CONGR; BEAL_CONE_MIX_GROUP_LEMMA;
    BEAL_CONE_SEPARATION_IXPROD]);;

let BEAL_CONE_PROOF_ORD_TAP_GROUP = prove
 (`!(L:beal_pm) X Y (G:(idx)group) b f S p.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\ FINITE Y /\
        abelian_group G /\ group_carrier G = Y /\
        beal_cone_body L X b /\ (!x. x IN X ==> f x IN Y) /\ FINITE S /\
        beal_cone_body_sep L X b /\ ~(S = {}) /\
        beal_cone_proof_holds L X b (beal_cone_body_taps L X S f)
        ==> beal_cone_body_ord L X
              (beal_cone_body_add L X b (beal_cone_body_tap L X p f)) <=
            beal_cone_body_ord L X b +
            (tr_tensor_flat_width (p INSERT S) - tr_tensor_flat_width S) *
            lib_rlog(&(CARD Y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?a:real^2. a IN S` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CONE_SEPARATION_IXPROD) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ixprod X Y
        ==> group_mul (G:(idx)group) (f (ixfst z)) (ixsnd z) IN Y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE((p:real^2) INSERT S) /\ ~(p INSERT S = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY]; ALL_TAC] THEN
  MP_TAC(INST [`beal_cone_body_taps (L:beal_pm) Y S (\x:idx. x)`,`c:beal_body`]
    (SPEC_ALL BEAL_CONE_PROOF_MIXING)) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_TAPS; BEAL_CONE_BODY_TAPS] THEN
  SUBGOAL_THEN
   `beal_cone_proof_holds (L:beal_pm) (ixprod X Y)
      (beal_cone_body_comap L X (ixprod X Y) b ixfst)
      (beal_cone_body_taps L (ixprod X Y) S (\z:idx. (f:idx->idx) (ixfst z)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `ixprod (X:idx->bool) Y`;
                   `b:beal_body`;
                   `beal_cone_body_taps (L:beal_pm) X S (f:idx->idx)`;
                   `ixfst`] BEAL_CONE_PROOF_HOLDS_COMAP) THEN
    ASM_SIMP_TAC[BEAL_CONE_BODY_TAPS; BEAL_CONE_BODY_COMAP_TAPS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `ixprod (X:idx->bool) Y`;
     `beal_cone_body_comap (L:beal_pm) X (ixprod X Y) b ixfst`;
     `S:real^2->bool`; `\z:idx. (f:idx->idx) (ixfst z)`;
     `\z:idx. group_mul (G:(idx)group) (f (ixfst z)) (ixsnd z)`;
     `ixsnd`] BEAL_CONE_PROOF_HOLDS_SWAP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL_LCANCEL; BEAL_CONE_BODY_COMAP];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_add (L:beal_pm) (ixprod X Y)
      (beal_cone_body_add L (ixprod X Y)
         (beal_cone_body_comap L X (ixprod X Y) b ixfst)
         (beal_cone_body_taps L (ixprod X Y) S ixsnd))
      (beal_cone_body_tap L (ixprod X Y) p ixsnd) =
    beal_cone_body_add L (ixprod X Y)
      (beal_cone_body_comap L X (ixprod X Y) b ixfst)
      (beal_cone_body_comap L Y (ixprod X Y)
         (beal_cone_body_taps L Y (p INSERT S) (\x:idx. x)) ixsnd)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_COMAP_TAPS; ETA_AX;
                 BEAL_CONE_PROOF_TAPS_INSERT] THEN
    ASM_SMT_TAC[BEAL_CONE_BODY_ADD_SYM; BEAL_CONE_BODY_TAP; BEAL_CONE_BODY_TAPS;
      BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_COMAP];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_PROOF_ORD_PROD; BEAL_CONE_BODY_TAPS; BEAL_CONE_BODY_SEP_TAPS;
    BEAL_CONE_PROOF_ORD_TAPS; BEAL_CONE_PROOF_HOLDS_AT_MEM;
      BEAL_CONE_PROOF_HOLDS_TAPS]);;

(* ------------------------------------------------------------------------- *)
(* Width increment bound (Y a finite set of any type).                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_MIX_ORD_TAPS_LE_GROUP = prove
 (`!(L:beal_pm) X Y (G:(idx)group) b f S tt.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\ FINITE Y /\
        abelian_group G /\ group_carrier G = Y /\
        beal_cone_body L X b /\ (!x. x IN X ==> f x IN Y) /\ FINITE S /\
        beal_cone_body_sep L X b /\ ~(S = {}) /\
        beal_cone_proof_holds L X b (beal_cone_body_taps L X S f) /\
        FINITE tt
        ==> beal_cone_body_ord L X
              (beal_cone_body_add L X b (beal_cone_body_taps L X tt f)) <=
            beal_cone_body_ord L X b +
            (tr_tensor_flat_width (S UNION tt) - tr_tensor_flat_width S) *
            lib_rlog(&(CARD Y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 12 DISCH_TAC THEN
  SPEC_TAC(`tt:real^2->bool`,`tt:real^2->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_TAPS_EMPTY; BEAL_CONE_BODY_ADD_RZERO; UNION_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:real^2`; `tt:real^2->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_cone_body_add (L:beal_pm) X b
      (beal_cone_body_taps L X (p INSERT tt) (f:idx->idx)) =
    beal_cone_body_add L X
      (beal_cone_body_add L X b (beal_cone_body_taps L X tt f))
      (beal_cone_body_tap L X p f)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PROOF_TAPS_INSERT; BEAL_CONE_BODY_ADD_SYM;
     BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_TAPS; BEAL_CONE_BODY_TAP];
    ALL_TAC] THEN
  SUBGOAL_THEN `S UNION (p:real^2) INSERT tt = p INSERT (S UNION tt)`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `Y:idx->bool`; `G:(idx)group`;
     `beal_cone_body_add (L:beal_pm) X b (beal_cone_body_taps L X tt (f:idx->idx))`;
     `f:idx->idx`; `S UNION tt:real^2->bool`; `p:real^2`]
     BEAL_CONE_PROOF_ORD_TAP_GROUP) THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD; FINITE_UNION; BEAL_CONE_BODY_SEP_ADD_RIGHT;
    BEAL_CONE_PROOF_HOLDS_UNION;
    BEAL_CONE_PROOF_HOLDS_RIGHT; BEAL_CONE_PROOF_HOLDS_LEFT;
    BEAL_CONE_PROOF_HOLDS_TAPS; BEAL_CONE_BODY_TAPS]);;

let BEAL_CONE_MIX_ALPHABET_GROUP = prove
 (`!Y:B->bool.
        FINITE Y /\ ~(Y = {})
        ==> ?(G:(idx)group) (e:B->idx).
                abelian_group G /\ FINITE(group_carrier G) /\
                CARD(group_carrier G) = CARD Y /\
                (!y. y IN Y ==> e y IN group_carrier G) /\
                (!y y'. y IN Y /\ y' IN Y /\ e y = e y' ==> y = y')`,
  GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = CARD(Y:B->bool)` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[CARD_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPEC `integer_mod_group n` BEAL_IX_GROUP) THEN
  ASM_REWRITE_TAC[FINITE_INTEGER_MOD_GROUP] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `group_carrier(integer_mod_group n)` BEAL_IX_CODE) THEN
  ASM_SIMP_TAC[FINITE_INTEGER_MOD_GROUP; ORDER_INTEGER_MOD_GROUP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `Y:B->bool` BEAL_IX_CODE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`beal_ix_group (integer_mod_group n)`; `beal_ix_code (Y:B->bool)`] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_ISOMORPHISM_IMP_ISOMORPHIC; ISOMORPHIC_GROUP_ABELIANNESS;
     ABELIAN_INTEGER_MOD_GROUP];
    ASM SET_TAC[]]);;

(* With a nonempty set S of sites already tapping f, adding copies on tt     *)
(* costs at most the width increase times log alphabet size                  *)
let BEAL_CONE_PROOF_ORD_TAPS_LE = prove
 (`!(L:beal_pm) X (Y:B->bool) b f S tt.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\ FINITE Y /\
        beal_cone_body L X b /\ (!x. x IN X ==> f x IN Y) /\ FINITE S /\
        beal_cone_body_sep L X b /\ ~(S = {}) /\
        beal_cone_proof_holds L X b (beal_cone_body_taps L X S f) /\
        FINITE tt
        ==> beal_cone_body_ord L X
              (beal_cone_body_add L X b (beal_cone_body_taps L X tt f)) <=
            beal_cone_body_ord L X b +
            (tr_tensor_flat_width (S UNION tt) - tr_tensor_flat_width S) *
            lib_rlog(&(CARD Y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Y:B->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CONE_MIX_ALPHABET_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:(idx)group`
    (X_CHOOSE_THEN `e:B->idx` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!tt'. beal_cone_body_taps (L:beal_pm) X tt' (\x:idx. (e:B->idx) (f x)) =
          beal_cone_body_taps L X tt' f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PROOF_TAPS_CONGR];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_MIX_ORD_TAPS_LE_GROUP]);;

let BEAL_CONE_PROOF_ORD_TAPS_IMAGE = prove
 (`!(L:beal_pm) X b (f:idx->B) S tt.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ FINITE S /\
        beal_cone_body_sep L X b /\ ~(S = {}) /\
        beal_cone_proof_holds L X b (beal_cone_body_taps L X S f) /\
        FINITE tt
        ==> beal_cone_body_ord L X
              (beal_cone_body_add L X b (beal_cone_body_taps L X tt f)) <=
            beal_cone_body_ord L X b +
            (tr_tensor_flat_width (S UNION tt) - tr_tensor_flat_width S) *
            lib_rlog(&(CARD (IMAGE f X)))`,
  ASM_SMT_TAC[BEAL_CONE_PROOF_ORD_TAPS_LE; FINITE_IMAGE; FUN_IN_IMAGE]);;

type_invention_error := false;;
