(* ========================================================================= *)
(* Separation: bodies that carry taps jointly determining a function of the  *)
(* assignment (beal_cone_body_encodes), separating bodies                    *)
(* (beal_cone_body_sep: they determine the assignment itself), and the       *)
(* closure of both under sums, pullbacks, changes of sites and products.     *)
(*                                                                           *)
(*   beal_cone_body_encodes L X b f    b carries taps jointly determining f  *)
(*   beal_cone_body_sep L X b          b is separating: it encodes the       *)
(*                                     identity                              *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_tap.ml).                                 *)
(* - The view in the definition of beal_cone_body_encodes is a view with     *)
(*   carrier X.                                                              *)
(* - The encoded function is f:idx->B for any type B; only its values on X   *)
(*   matter (BEAL_CONE_BODY_ENCODES_MONO has its hypothesis on X only, so    *)
(*   that it also changes the presentation of the value: the pair            *)
(*   (ixfst p,ixsnd p) and the code p on a product).                         *)
(* - The product of two carriers is ixprod X Y with the projections ixfst,   *)
(*   ixsnd; a finite product is ixpi J Y over a finite set J of any type C,  *)
(*   with the coordinates \x. ixapp J x i.                                   *)
(* - In BEAL_CONE_BODY_SEP_COMAP the map r is injective on the carrier Y.    *)
(* - BEAL_CONE_BODY_ENCODES_PI: f:idx->idx has its values in ixpi J Y        *)
(*   (codes) and the components are \x. ixapp J (f x) i: the form in which   *)
(*   BEAL_CONE_BODY_SEP_PI (the only user) applies it, with f the identity.  *)
(* - BEAL_CONE_BODY_ENCODES_MONO is proved from the definition without       *)
(*   typing hypotheses.                                                      *)
(* - The statements hold at the junk values too (X empty, J empty in         *)
(*   BEAL_CONE_BODY_ENCODES_PI and _SEP_PI).                                 *)
(* Inputs: Beal/beal_cone_tap.ml (beal_cone_body_view, _tap, _taps and their *)
(* calculus; through it Beal/beal_cone_body.ml).                             *)
(* beal_cone_body_sep is a hypothesis of 12 of the 20 laws of                *)
(* Beal/beal_cone.ml.                                                        *)
(* On the proofs: the view of the definition is kept                         *)
(* (BEAL_CONE_BODY_ENCODES_ADD_RIGHT), joined (_ENCODES_PAIR:                *)
(* BEAL_CONE_BODY_VIEW_SUP; _ENCODES_PI: BEAL_CONE_BODY_VIEW_JOIN and        *)
(* absorption of a finite sum), pulled back (_ENCODES_COMAP:                 *)
(* BEAL_CONE_BODY_COMAP_VIEW, _COMAP_ADD, _COMAP_MONO) or moved              *)
(* (_ENCODES_MAP: BEAL_CONE_BODY_MAP_VIEW, _ADD_MAP, _MAP_MONO);             *)
(* BEAL_CONE_BODY_SEP_PROD from _ENCODES_PAIR on the codes of pairs;         *)
(* _SEP_PI from _ENCODES_PI with one term of the sum taken out.              *)
(* Auxiliary lemmas, prefix BEAL_CONE_SEPARATION_: _ADD_RCOMM                *)
(* ((b + c) + d = (b + d) + c), _ADD_MONO_RIGHT, _ADD_MONO2 (monotonicity of *)
(* the sum of bodies in the right argument, in both), _SUM_DELETE (a finite  *)
(* sum is one term plus the sum over the rest), _ABSORB_SUM (a body that     *)
(* absorbs every term absorbs the finite sum).                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 31 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_tap.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* b carries taps jointly determining f *)
let beal_cone_body_encodes = new_definition
 `beal_cone_body_encodes (L:beal_pm) (X:idx->bool) (b:beal_body)
                         (f:idx->B) <=>
    ?V:(real^2)view.
        rh_view_carrier V = X /\
        beal_cone_body_add L X b (beal_cone_body_view L X V) SUBSET b /\
        !x x'. (!a. rh_view_rel V a x x') ==> f x = f x'`;;

let beal_cone_body_sep = new_definition
 `beal_cone_body_sep (L:beal_pm) (X:idx->bool) (b:beal_body) <=>
    beal_cone_body_encodes L X b (\x:idx. x)`;;

(* ------------------------------------------------------------------------- *)
(* Bodies that encode a function.                                            *)
(* ------------------------------------------------------------------------- *)

(* The hypothesis is needed on X only *)
let BEAL_CONE_BODY_ENCODES_MONO = prove
 (`!(L:beal_pm) X b (f:idx->B) (g:idx->C).
        beal_cone_body_encodes L X b f /\
        (!x x'. x IN X /\ x' IN X /\ f x = f x' ==> g x = g x')
        ==> beal_cone_body_encodes L X b g`,
  ASM_SMT_TAC[beal_cone_body_encodes; RH_VIEW_REL_IN]);;

(* Auxiliary lemmas: the algebra of the monoid of bodies (right              *)
(* commutativity, monotonicity in the right argument and in both), a sum     *)
(* over a finite set with one term taken out, and absorption of a finite     *)
(* sum.                                                                      *)
let BEAL_CONE_SEPARATION_ADD_RCOMM = prove
 (`!(L:beal_pm) X b c d.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body L X d
        ==> beal_cone_body_add L X (beal_cone_body_add L X b c) d =
            beal_cone_body_add L X (beal_cone_body_add L X b d) c`,
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_ADD_SYM]);;

let BEAL_CONE_SEPARATION_ADD_MONO_RIGHT = prove
 (`!(L:beal_pm) X b c d.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body L X d /\ c SUBSET d
        ==> beal_cone_body_add L X b c SUBSET beal_cone_body_add L X b d`,
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD_MONO; BEAL_CONE_BODY_ADD_SYM]);;

let BEAL_CONE_SEPARATION_ADD_MONO2 = prove
 (`!(L:beal_pm) X b b' c c'.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X b' /\ beal_cone_body L X c /\
        beal_cone_body L X c' /\ b SUBSET b' /\ c SUBSET c'
        ==> beal_cone_body_add L X b c SUBSET beal_cone_body_add L X b' c'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `beal_cone_body_add (L:beal_pm) X b' c` THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD_MONO; BEAL_CONE_SEPARATION_ADD_MONO_RIGHT]);;

let BEAL_CONE_SEPARATION_SUM_DELETE = prove
 (`!(L:beal_pm) X (J:B->bool) v i.
        beal_cone_price_model L /\ FINITE J /\
        (!j. j IN J ==> beal_cone_body L X (v j)) /\ i IN J
        ==> beal_cone_body_sum L X J v =
            beal_cone_body_add L X (v i)
              (beal_cone_body_sum L X (J DELETE i) v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `J = (i:B) INSERT (J DELETE i)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th])
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_SUM_CLAUSES; FINITE_DELETE]);;

let BEAL_CONE_SEPARATION_ABSORB_SUM = prove
 (`!(L:beal_pm) X b (J:B->bool) v.
        beal_cone_price_model L /\ beal_cone_body L X b /\ FINITE J /\
        (!j. j IN J
             ==> beal_cone_body L X (v j) /\
                 beal_cone_body_add L X b (v j) SUBSET b)
        ==> beal_cone_body_add L X b (beal_cone_body_sum L X J v) SUBSET b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_CONE_BODY_SUM_CLAUSES; BEAL_CONE_BODY_ADD_RZERO;
                 SUBSET_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:B`; `J:B->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_SUM_CLAUSES; FORALL_IN_INSERT;
    BEAL_CONE_BODY_SUM; GSYM BEAL_CONE_BODY_ADD_ASSOC] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD_MONO; BEAL_CONE_BODY_ADD;
    BEAL_CONE_BODY_SUM]);;

let BEAL_CONE_BODY_ENCODES_ADD_RIGHT = prove
 (`!(L:beal_pm) X b c (f:idx->B).
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_body_encodes L X b f
        ==> beal_cone_body_encodes L X (beal_cone_body_add L X b c) f`,
  ASM_SMT_TAC[beal_cone_body_encodes; BEAL_CONE_BODY_VIEW;
    BEAL_CONE_SEPARATION_ADD_RCOMM; BEAL_CONE_BODY_ADD_MONO;
    BEAL_CONE_BODY_ADD]);;

let BEAL_CONE_BODY_ENCODES_ADD_LEFT = prove
 (`!(L:beal_pm) X b c (f:idx->B).
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_body_encodes L X b f
        ==> beal_cone_body_encodes L X (beal_cone_body_add L X c b) f`,
  ASM_SMT_TAC[BEAL_CONE_BODY_ENCODES_ADD_RIGHT; BEAL_CONE_BODY_ADD_SYM]);;

let BEAL_CONE_BODY_ENCODES_PAIR = prove
 (`!(L:beal_pm) X b (f:idx->B) (g:idx->C).
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b /\
        beal_cone_body_encodes L X b f /\ beal_cone_body_encodes L X b g
        ==> beal_cone_body_encodes L X b (\x. f x,g x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_body_encodes] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `V:(real^2)view` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `W:(real^2)view` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `rh_view_sup (V:(real^2)view) W` THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_SUP; INTER_IDEMPOT; PAIR_EQ] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_VIEW_SUP; BEAL_CONE_BODY_VIEW;
    GSYM BEAL_CONE_BODY_ADD_ASSOC] THEN
  TRANS_TAC SUBSET_TRANS `beal_cone_body_add (L:beal_pm) X b
    (beal_cone_body_view L X W)` THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD_MONO; BEAL_CONE_BODY_ADD;
    BEAL_CONE_BODY_VIEW]);;

let BEAL_CONE_BODY_ENCODES_COMAP = prove
 (`!(L:beal_pm) X Z b (f:idx->B) r.
        beal_cone_price_model L /\ FINITE X /\ FINITE Z /\
        beal_cone_body L X b /\ beal_cone_body_encodes L X b f /\
        (!z. z IN Z ==> r z IN X)
        ==> beal_cone_body_encodes L Z (beal_cone_body_comap L X Z b r)
                                   (\z. f (r z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_body_encodes] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `V:(real^2)view` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  EXISTS_TAC `rh_view_comap Z (V:(real^2)view) r` THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_COMAP] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_COMAP_VIEW;
    BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_COMAP_MONO; BEAL_CONE_BODY_ADD]);;

let BEAL_CONE_BODY_ENCODES_MAP = prove
 (`!(L:beal_pm) X b (f:idx->B) p.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X b /\ beal_cone_body_encodes L X b f
        ==> beal_cone_body_encodes L X (beal_cone_body_map L X b p) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_body_encodes] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(real^2)view` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `rh_view_map (V:(real^2)view) (p:real^2->real^2)` THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_MAP] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_VIEW; BEAL_CONE_BODY_MAP_VIEW;
    BEAL_CONE_BODY_ADD_MAP; BEAL_CONE_BODY_MAP_MONO; BEAL_CONE_BODY_ADD]);;

(* f has its values in the codes ixpi J Y *)
let BEAL_CONE_BODY_ENCODES_PI = prove
 (`!(L:beal_pm) X b (J:C->bool) Y f.
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b /\
        FINITE J /\ (!x. x IN X ==> f x IN ixpi J Y) /\
        (!i. i IN J ==> beal_cone_body_encodes L X b (\x. ixapp J (f x) i))
        ==> beal_cone_body_encodes L X b f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_body_encodes] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `v:C->(real^2)view` THEN DISCH_TAC THEN
  EXISTS_TAC `rh_view_join X (J:C->bool) (v:C->(real^2)view)` THEN
  ASM_SIMP_TAC[RH_VIEW_REL_JOIN] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_VIEW_JOIN; BEAL_CONE_SEPARATION_ABSORB_SUM;
    BEAL_CONE_BODY_VIEW; TR_BASIC_IXPI_EXT]);;

(* ------------------------------------------------------------------------- *)
(* Separating bodies.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_BODY_SEP_ADD_RIGHT = prove
 (`!(L:beal_pm) X b c.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_body_sep L X b
        ==> beal_cone_body_sep L X (beal_cone_body_add L X b c)`,
  ASM_SMT_TAC[beal_cone_body_sep; BEAL_CONE_BODY_ENCODES_ADD_RIGHT]);;

let BEAL_CONE_BODY_SEP_ADD_LEFT = prove
 (`!(L:beal_pm) X b c.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_body_sep L X b
        ==> beal_cone_body_sep L X (beal_cone_body_add L X c b)`,
  ASM_SMT_TAC[beal_cone_body_sep; BEAL_CONE_BODY_ENCODES_ADD_LEFT]);;

let BEAL_CONE_BODY_SEP_ENCODES_COMAP = prove
 (`!(L:beal_pm) X Y b r.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        beal_cone_body L X b /\ beal_cone_body_sep L X b /\
        (!y. y IN Y ==> r y IN X)
        ==> beal_cone_body_encodes L Y (beal_cone_body_comap L X Y b r) r`,
  ASM_SMT_TAC[BEAL_CONE_BODY_ENCODES_COMAP; beal_cone_body_sep; ETA_AX]);;

let BEAL_CONE_BODY_SEP_COMAP = prove
 (`!(L:beal_pm) X Y b r.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        beal_cone_body L X b /\ beal_cone_body_sep L X b /\
        (!y. y IN Y ==> r y IN X) /\
        (!y y'. y IN Y /\ y' IN Y /\ r y = r y' ==> y = y')
        ==> beal_cone_body_sep L Y (beal_cone_body_comap L X Y b r)`,
  ASM_SMT_TAC[beal_cone_body_sep; BEAL_CONE_BODY_ENCODES_MONO;
    BEAL_CONE_BODY_SEP_ENCODES_COMAP]);;

let BEAL_CONE_BODY_SEP_MAP = prove
 (`!(L:beal_pm) X b p.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X b /\ beal_cone_body_sep L X b
        ==> beal_cone_body_sep L X (beal_cone_body_map L X b p)`,
  ASM_SMT_TAC[beal_cone_body_sep; BEAL_CONE_BODY_ENCODES_MAP]);;

let BEAL_CONE_BODY_SEP_SHIFT = prove
 (`!(L:beal_pm) X b a.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X b /\ beal_cone_body_sep L X b
        ==> beal_cone_body_sep L X (beal_cone_body_shift L X b a)`,
  ASM_SMT_TAC[beal_cone_body_shift; BEAL_CONE_BODY_SEP_MAP]);;

(* The product setting: the product of finite sets with its projections, and *)
(* the pullbacks of two bodies along the projections                         *)
let BEAL_CONE_SEPARATION_IXPROD = prove
 (`!X Y. FINITE X /\ FINITE Y
         ==> FINITE(ixprod X Y) /\
             (!p. p IN ixprod X Y ==> ixfst p IN X) /\
             (!p. p IN ixprod X Y ==> ixsnd p IN Y)`,
  SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_FST_SND]);;

let BEAL_CONE_SEPARATION_PROD_BODIES = prove
 (`!(L:beal_pm) X Y b c.
        beal_cone_price_model L /\ beal_cone_body L X b /\ beal_cone_body L Y c
        ==> beal_cone_body L (ixprod X Y)
              (beal_cone_body_comap L X (ixprod X Y) b ixfst) /\
            beal_cone_body L (ixprod X Y)
              (beal_cone_body_comap L Y (ixprod X Y) c ixsnd)`,
  MESON_TAC[BEAL_CONE_BODY_COMAP; TR_BASIC_IXPROD_FST_SND]);;

let BEAL_CONE_BODY_SEP_PROD = prove
 (`!(L:beal_pm) X Y b c.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        beal_cone_body L X b /\ beal_cone_body L Y c /\
        beal_cone_body_sep L X b /\ beal_cone_body_sep L Y c
        ==> beal_cone_body_sep L (ixprod X Y)
              (beal_cone_body_add L (ixprod X Y)
                 (beal_cone_body_comap L X (ixprod X Y) b ixfst)
                 (beal_cone_body_comap L Y (ixprod X Y) c ixsnd))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_body_sep] THEN
  MATCH_MP_TAC(ISPECL
   [`L:beal_pm`; `ixprod X Y`;
    `beal_cone_body_add (L:beal_pm) (ixprod X Y)
       (beal_cone_body_comap L X (ixprod X Y) b ixfst)
       (beal_cone_body_comap L Y (ixprod X Y) c ixsnd)`;
    `\p:idx. ixfst p,ixsnd p`; `\p:idx. p`] BEAL_CONE_BODY_ENCODES_MONO) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_ENCODES_PAIR THEN
    ASM_SMT_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_ENCODES_ADD_RIGHT;
      BEAL_CONE_BODY_SEP_ENCODES_COMAP; BEAL_CONE_BODY_ENCODES_ADD_LEFT;
        BEAL_CONE_SEPARATION_PROD_BODIES; BEAL_CONE_SEPARATION_IXPROD];
    REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[TR_BASIC_IXPROD_FST_SND]]);;

let BEAL_CONE_BODY_SEP_PI = prove
 (`!(L:beal_pm) (J:C->bool) Y b.
        beal_cone_price_model L /\ FINITE J /\
        (!i. i IN J
             ==> FINITE (Y i) /\ beal_cone_body L (Y i) (b i) /\
                 beal_cone_body_sep L (Y i) (b i))
        ==> beal_cone_body_sep L (ixpi J Y)
              (beal_cone_body_sum L (ixpi J Y) J
                 (\i. beal_cone_body_comap L (Y i) (ixpi J Y) (b i)
                        (\x. ixapp J x i)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `v = \i:C. beal_cone_body_comap (L:beal_pm) (Y i) (ixpi J Y) (b i)
                (\x. ixapp J x i)` THEN
  REWRITE_TAC[beal_cone_body_sep] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_ENCODES_PI THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_SUM; BEAL_CONE_SEPARATION_SUM_DELETE;
    BEAL_CONE_BODY_ENCODES_ADD_RIGHT; FINITE_DELETE;
    BEAL_CONE_BODY_SEP_ENCODES_COMAP; BEAL_CONE_BODY_COMAP;
      TR_BASIC_FINITE_IXPI; TR_BASIC_IXAPP_IN_IXPI]);;

let BEAL_CONE_BODY_SEP_VIEW = prove
 (`!(L:beal_pm) X V.
        beal_cone_price_model L /\ FINITE X /\ rh_view_carrier V = X /\
        rh_view_separates V
        ==> beal_cone_body_sep L X (beal_cone_body_view L X V)`,
  ASM_SMT_TAC[beal_cone_body_sep; beal_cone_body_encodes;
    BEAL_CONE_BODY_VIEW_ADD_SELF; rh_view_separates]);;

let BEAL_CONE_BODY_ENCODES_TAP = prove
 (`!(L:beal_pm) X a (f:idx->B).
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_body_encodes L X (beal_cone_body_tap L X a f) f`,
  ASM_SMT_TAC[beal_cone_body_encodes; beal_cone_body_tap; RH_VIEW_REL_COPY;
    BEAL_CONE_BODY_VIEW_ADD_SELF]);;

let BEAL_CONE_BODY_SEP_TAP = prove
 (`!(L:beal_pm) X a.
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_body_sep L X (beal_cone_body_tap L X a (\x:idx. x))`,
  ASM_SMT_TAC[beal_cone_body_sep; BEAL_CONE_BODY_ENCODES_TAP]);;

let BEAL_CONE_BODY_ENCODES_TAPS = prove
 (`!(L:beal_pm) X S (f:idx->B).
        beal_cone_price_model L /\ FINITE X /\ FINITE S /\ ~(S = {})
        ==> beal_cone_body_encodes L X (beal_cone_body_taps L X S f) f`,
  ASM_SMT_TAC[beal_cone_body_encodes; beal_cone_body_taps; RH_VIEW_REL_COPIES;
    BEAL_CONE_BODY_VIEW_ADD_SELF]);;

let BEAL_CONE_BODY_SEP_TAPS = prove
 (`!(L:beal_pm) X S.
        beal_cone_price_model L /\ FINITE X /\ FINITE S /\ ~(S = {})
        ==> beal_cone_body_sep L X (beal_cone_body_taps L X S (\x:idx. x))`,
  ASM_SMT_TAC[beal_cone_body_sep; BEAL_CONE_BODY_ENCODES_TAPS]);;

type_invention_error := false;;
