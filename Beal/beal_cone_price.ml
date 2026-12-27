(* ========================================================================= *)
(* The rear taps of a product presentation, the ordinary price of a body,    *)
(* the cone price (the limit of the ordinary prices with rear taps at scale  *)
(* r, minus r times the base width), comparison of bodies in all separated   *)
(* contexts (beal_cone_body_frame_le), the formal interpolation              *)
(* beal_cone_body_slide, and the restriction of a power of a body to a set   *)
(* of words (beal_cone_body_batch).                                          *)
(*                                                                           *)
(*   beal_cone_sector_rear_side sg s       the rear chain on one side        *)
(*   beal_cone_sector_rear si              the rear of the sector si         *)
(*   beal_cone_rows_backs R r              the rear taps at scale r (a view) *)
(*   beal_cone_rows_base R                 the base width                    *)
(*   beal_cone_rows_drift R a              the drift (translation cost)      *)
(*   beal_cone_env_drift A a               the drift of the rows of A        *)
(*   beal_cone_body_ord L X b              the ordinary price                *)
(*   beal_cone_body_backed L X b R r       b with the backs added            *)
(*   beal_cone_body_cost L X b A           the cone price                    *)
(*   beal_cone_body_frame_le L X b c d     adding b costs at most d more     *)
(*                                         than adding c                     *)
(*   beal_cone_body_slide L t X b c e      the interpolation (inductive)     *)
(*   beal_cone_body_batch L X b n s        the batch (s SUBSET ixpow X n)    *)
(* The rules of beal_cone_body_slide are BEAL_CONE_BODY_SLIDE_REFL, _ADD,    *)
(* _COMAP, _SHIFT, _LEG.                                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The logarithm is lib_rlog (Tensor/lib_real_log.ml: the log of the       *)
(*   absolute value, 0 at 0) everywhere; the size of an alphabet is CARD of  *)
(*   the set beal_cone_rows_alpha R i (finite and nonempty when the carrier  *)
(*   is: BEAL_CONE_ROWS_ALPHA_FINITE, _NONEMPTY); the width is               *)
(*   tr_tensor_flat_width; the plane vector with entries x, y is             *)
(*   vector[x; y]:real^2.                                                    *)
(* - beal_cone_body_ord: the real price is rh_flex_price_real                *)
(*   (beal_cone_pm_price L).                                                 *)
(* - beal_cone_body_cost: the limit at_posinfinity is chosen by @ (arbitrary *)
(*   when there is none; BEAL_CONE_BODY_COST_UNIQUE). The carrier X is an    *)
(*   argument, as for every operation on bodies; the statements have         *)
(*   beal_cone_env_carrier A = X.                                            *)
(* - beal_cone_body_frame_le quantifies over the finite nonempty sets Y of   *)
(*   idx; f : Y -> X is f with !y. y IN Y ==> f y IN X; s is a body on Y.    *)
(* - beal_cone_body_slide is an inductive predicate in which the carrier X   *)
(*   is an argument (it varies along the rule _COMAP). The rules carry the   *)
(*   typing as premises (b a body in _REFL; f into X in _COMAP; legs, f and  *)
(*   the scalars in the carrier in _LEG), so that a slide implies that its   *)
(*   three arguments are bodies on X (BEAL_CONE_BODY_SLIDE_BODY). In the     *)
(*   rule _LEG the index set is a finite set J of idx (an inductive          *)
(*   definition cannot quantify over a type; generating families indexed by  *)
(*   another type are first moved to idx: BEAL_CONE_BODY_SLIDE_LEG_ANY), and *)
(*   that a scalar is not zero is the pair: in the carrier, not ring_0.      *)
(* - beal_cone_body_batch: the words are the codes ixpow X n                 *)
(*   (Tensor/tr_basic.ml: ixfun {i | i < n} w, letters ixapp {i | i < n} x   *)
(*   i); a set s of words is s SUBSET ixpow X n, and the batch is a body on  *)
(*   the set s. The number n is an argument.                                 *)
(* - BEAL_CONE_BODY_FRAME_LE_TRANS and _FRAME_LE_MONO are proved from the    *)
(*   definition without typing hypotheses.                                   *)
(* - The typing of the batch (BEAL_CONE_BODY_BATCH) does not need FINITE s.  *)
(* The typing of the other constructions: BEAL_CONE_SECTOR_REAR_FINITE,      *)
(* BEAL_CONE_ROWS_BACKS (the carrier of the view), BEAL_CONE_BODY_BACKED     *)
(* (the result is a body).                                                   *)
(* Inputs: Beal/beal_cone_environment.ml (rows, environments);               *)
(* Beal/beal_cone_separation.ml (beal_cone_body_sep; through it              *)
(* Beal/beal_cone_tap.ml and Beal/beal_cone_body.ml);                        *)
(* Beal/beal_cone_at_site.ml (the rule _LEG; through it                      *)
(* Beal/beal_cone_leg.ml); Tensor/rh_price_defs.ml, Tensor/lib_real_log.ml,  *)
(* Tensor/tr_tensor_flat_defs.ml through Beal/beal_prelude.ml.               *)
(* The statements hold at the junk values too (J empty in                    *)
(* BEAL_CONE_BODY_SLIDE_SUM and in the rule _LEG).                           *)
(* Proofs. BEAL_CONE_BODY_FRAME_LE_ADD_LEFT by BEAL_CONE_BODY_COMAP_ADD,     *)
(* associativity and BEAL_CONE_BODY_SEP_ADD_RIGHT; _FRAME_LE_COMAP by        *)
(* BEAL_CONE_BODY_COMAP_COMAP; BEAL_CONE_BODY_SLIDE_TAP is the rule _REFL at *)
(* the origin, shifted; BEAL_CONE_BODY_SLIDE_SUM by induction on the index   *)
(* set.                                                                      *)
(* BEAL_CONE_BODY_SLIDE_LEG_ANY moves the generating families to a finite    *)
(* set of idx (BEAL_CONE_LEG_GEN_REINDEX).                                   *)
(* Lemmas with the prefix BEAL_CONE_PRICE_: _FINITE_IDX (a finite set of any *)
(* type is the image of a finite set of idx), _SUM_CONGR (the finite sum of  *)
(* bodies depends on the family on the index set only).                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 41 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_environment.ml";;
needs "Beal/beal_cone_separation.ml";;
needs "Beal/beal_cone_at_site.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Backs.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* The rear chain on one side (its two vertices) *)
let beal_cone_sector_rear_side = new_definition
 `beal_cone_sector_rear_side (sg:real) (s:real) =
    {(vector[sg * inv(&1 + max s (&0)); inv(&1 + max s (&0)) - &1]:real^2),
     (vector[sg * inv(&1 + max s (&0)); --s * inv(&1 + max s (&0))]:real^2)}`;;

let beal_cone_sector_rear = new_definition
 `beal_cone_sector_rear (si:beal_sector) =
    beal_cone_up (-- &1) INSERT
    (beal_cone_sector_rear_side (&1) (beal_cone_sector_hi si) UNION
     beal_cone_sector_rear_side (-- &1) (--(beal_cone_sector_lo si)))`;;

(* The rear is finite *)
let BEAL_CONE_SECTOR_REAR_FINITE = prove
 (`!si. FINITE (beal_cone_sector_rear si)`,
  REWRITE_TAC[beal_cone_sector_rear; beal_cone_sector_rear_side;
              FINITE_INSERT; FINITE_UNION; FINITE_EMPTY]);;

(* The backs: the rear taps at scale r *)
let beal_cone_rows_backs = new_definition
 `beal_cone_rows_backs (R:beal_rows) (r:real) =
    rh_view_map
      (rh_view_join (beal_cone_rows_carrier R) (beal_cone_rows_index R)
         (\i. rh_view_copies (beal_cone_rows_carrier R)
                (beal_cone_sector_rear (beal_cone_rows_tag R i))
                (\x. ixapp (beal_cone_rows_index R)
                           (beal_cone_rows_equiv R x) i)))
      (\p:real^2. r % p)`;;

(* The backs are a view on the carrier of the rows                           *)
let BEAL_CONE_ROWS_BACKS = prove
 (`!R r. beal_cone_rows R
         ==> rh_view_carrier (beal_cone_rows_backs R r) =
             beal_cone_rows_carrier R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_rows] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cone_rows_backs; RH_VIEW_REL_MAP; RH_VIEW_REL_JOIN;
    RH_VIEW_REL_COPIES; BEAL_CONE_SECTOR_REAR_FINITE] THEN
  SET_TAC[]);;

let BEAL_CONE_ROWS_BACKS_HAS = prove
 (`!R r. beal_cone_rows R
         ==> rh_view_has (beal_cone_rows_backs R r) (beal_cone_up (--r))
                         (\x:idx. x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_rows; BIJ; INJ] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_view_has; beal_cone_rows_backs; RH_VIEW_REL_MAP] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `beal_cone_up (-- &1)` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[GSYM BEAL_CONE_UP_MUL; REAL_ARITH `r * -- &1 = --r`;
    RH_VIEW_REL_JOIN; RH_VIEW_REL_COPIES; BEAL_CONE_SECTOR_REAR_FINITE] THEN
  ASM_SMT_TAC[beal_cone_sector_rear; TR_BASIC_IXPI_EXT]);;

let BEAL_CONE_ROWS_BACKS_SEPARATES = prove
 (`!R r. beal_cone_rows R ==> rh_view_separates (beal_cone_rows_backs R r)`,
  ASM_SMT_TAC[BEAL_CONE_ROWS_BACKS_HAS; rh_view_separates; rh_view_has]);;

(* The base: ordinary width budget for backs and origin taps at scale one    *)
let beal_cone_rows_base = new_definition
 `beal_cone_rows_base (R:beal_rows) =
    sum (beal_cone_rows_index R)
        (\i. tr_tensor_flat_width
               (vec 0 INSERT beal_cone_sector_rear (beal_cone_rows_tag R i)) *
             lib_rlog(&(CARD(beal_cone_rows_alpha R i))))`;;

(* The drift: translation cost *)
let beal_cone_rows_drift = new_definition
 `beal_cone_rows_drift (R:beal_rows) (a:real^2) =
    sum (beal_cone_rows_index R)
        (\i. beal_cone_sector_dot (beal_cone_rows_tag R i) a *
             lib_rlog(&(CARD(beal_cone_rows_alpha R i))))`;;

let beal_cone_env_drift = new_definition
 `beal_cone_env_drift (A:beal_env) (a:real^2) =
    beal_cone_rows_drift (beal_cone_env_rows A) a`;;

(* ------------------------------------------------------------------------- *)
(* Ordinary price, backed bodies, cone price.                                *)
(* ------------------------------------------------------------------------- *)

(* The ordinary price of the total *)
let beal_cone_body_ord = new_definition
 `beal_cone_body_ord (L:beal_pm) (X:idx->bool) (b:beal_body) =
    rh_flex_price_real (beal_cone_pm_price L)
      (beal_cone_fam_lay (beal_cone_body_out L X b))
      (beal_cone_fam_total (beal_cone_pm_ring L) X
                           (beal_cone_body_out L X b))`;;

(* The backed body: add backs *)
let beal_cone_body_backed = new_definition
 `beal_cone_body_backed (L:beal_pm) (X:idx->bool) (b:beal_body)
                        (R:beal_rows) (r:real) =
    beal_cone_body_add L X b
      (beal_cone_body_view L X (beal_cone_rows_backs R r))`;;

(* The backed body is a body *)
let BEAL_CONE_BODY_BACKED = prove
 (`!(L:beal_pm) X b R r.
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X
        ==> beal_cone_body L X (beal_cone_body_backed L X b R r)`,
  ASM_SMT_TAC[beal_cone_body_backed; BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_VIEW;
    BEAL_CONE_ROWS_BACKS]);;

let BEAL_CONE_BODY_SEP_BACKED = prove
 (`!(L:beal_pm) X b R r.
        beal_cone_price_model L /\ FINITE X /\ beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X
        ==> beal_cone_body_sep L X (beal_cone_body_backed L X b R r)`,
  ASM_SMT_TAC[beal_cone_body_backed; BEAL_CONE_BODY_SEP_ADD_LEFT;
    BEAL_CONE_BODY_VIEW; BEAL_CONE_ROWS_BACKS; BEAL_CONE_BODY_SEP_VIEW;
    BEAL_CONE_ROWS_BACKS_SEPARATES]);;

(* The cone price (dummy off separated bodies and nonempty assignments)      *)
let beal_cone_body_cost = new_definition
 `beal_cone_body_cost (L:beal_pm) (X:idx->bool) (b:beal_body) (A:beal_env) =
    @l. ((\r. beal_cone_body_ord L X
                (beal_cone_body_backed L X b (beal_cone_env_rows A) r) -
              r * beal_cone_rows_base (beal_cone_env_rows A)) ---> l)
        at_posinfinity`;;

(* The chosen limit is the limit when there is one                           *)
let BEAL_CONE_BODY_COST_UNIQUE = prove
 (`!(L:beal_pm) X b A l.
        ((\r. beal_cone_body_ord L X
                (beal_cone_body_backed L X b (beal_cone_env_rows A) r) -
              r * beal_cone_rows_base (beal_cone_env_rows A)) ---> l)
        at_posinfinity
        ==> beal_cone_body_cost L X b A = l`,
  ASM_SMT_TAC[beal_cone_body_cost; REALLIM_UNIQUE;
    TRIVIAL_LIMIT_AT_POSINFINITY]);;

(* ------------------------------------------------------------------------- *)
(* beal_cone_body_frame_le: adding b costs at most d more than adding c,     *)
(* universally in ordinary-price contexts with separation.                   *)
(* ------------------------------------------------------------------------- *)

let beal_cone_body_frame_le = new_definition
 `beal_cone_body_frame_le (L:beal_pm) (X:idx->bool) (b:beal_body)
                          (c:beal_body) (d:real) <=>
    !Y f s. FINITE Y /\ ~(Y = {}) /\ (!y. y IN Y ==> f y IN X) /\
            beal_cone_body L Y s /\ beal_cone_body_sep L Y s
            ==> beal_cone_body_ord L Y
                  (beal_cone_body_add L Y s (beal_cone_body_comap L X Y b f)) <=
                beal_cone_body_ord L Y
                  (beal_cone_body_add L Y s (beal_cone_body_comap L X Y c f)) +
                d`;;

let BEAL_CONE_BODY_FRAME_LE_TRANS = prove
 (`!(L:beal_pm) X b c e d d'.
        beal_cone_body_frame_le L X b c d /\
        beal_cone_body_frame_le L X c e d'
        ==> beal_cone_body_frame_le L X b e (d + d')`,
  ASM_SMT_TAC[beal_cone_body_frame_le]);;

let BEAL_CONE_BODY_FRAME_LE_MONO = prove
 (`!(L:beal_pm) X b c d d'.
        beal_cone_body_frame_le L X b c d /\ d <= d'
        ==> beal_cone_body_frame_le L X b c d'`,
  ASM_SMT_TAC[beal_cone_body_frame_le]);;

let BEAL_CONE_BODY_FRAME_LE_ADD_LEFT = prove
 (`!(L:beal_pm) X a b c d.
        beal_cone_price_model L /\ beal_cone_body L X a /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_body_frame_le L X b c d
        ==> beal_cone_body_frame_le L X (beal_cone_body_add L X a b)
                                        (beal_cone_body_add L X a c) d`,
  ASM_SMT_TAC[beal_cone_body_frame_le; BEAL_CONE_BODY_COMAP;
    BEAL_CONE_BODY_COMAP_ADD; BEAL_CONE_BODY_ADD_ASSOC; BEAL_CONE_BODY_ADD;
    BEAL_CONE_BODY_SEP_ADD_RIGHT]);;

let BEAL_CONE_BODY_FRAME_LE_ADD_RIGHT = prove
 (`!(L:beal_pm) X a b c d.
        beal_cone_price_model L /\ beal_cone_body L X a /\
        beal_cone_body L X b /\ beal_cone_body L X c /\
        beal_cone_body_frame_le L X b c d
        ==> beal_cone_body_frame_le L X (beal_cone_body_add L X b a)
                                        (beal_cone_body_add L X c a) d`,
  ASM_SMT_TAC[BEAL_CONE_BODY_FRAME_LE_ADD_LEFT; BEAL_CONE_BODY_ADD_SYM]);;

let BEAL_CONE_BODY_FRAME_LE_ADD = prove
 (`!(L:beal_pm) X b c b' c' d d'.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ beal_cone_body L X b' /\
        beal_cone_body L X c' /\
        beal_cone_body_frame_le L X b c d /\
        beal_cone_body_frame_le L X b' c' d'
        ==> beal_cone_body_frame_le L X (beal_cone_body_add L X b b')
                                        (beal_cone_body_add L X c c') (d + d')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_TRANS THEN
  EXISTS_TAC `beal_cone_body_add (L:beal_pm) X c b'` THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_ADD_RIGHT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_CONE_BODY_FRAME_LE_ADD_LEFT THEN ASM_REWRITE_TAC[]]);;

let BEAL_CONE_BODY_FRAME_LE_COMAP = prove
 (`!(L:beal_pm) X Y b c d f.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        beal_cone_body L X c /\ (!y. y IN Y ==> f y IN X) /\
        beal_cone_body_frame_le L X b c d
        ==> beal_cone_body_frame_le L Y (beal_cone_body_comap L X Y b f)
                                        (beal_cone_body_comap L X Y c f) d`,
  ASM_SMT_TAC[beal_cone_body_frame_le; BEAL_CONE_BODY_COMAP_COMAP]);;

(* ------------------------------------------------------------------------- *)
(* The inductive predicate beal_cone_body_slide: a formal interpolation.     *)
(* beal_cone_body_slide L t X b0 b1 bm implies                               *)
(* price(bm) <= (1-t) price(b0) + t price(b1) for 0 <= t <= 1 (the laws      *)
(* BEAL_CONE_COSTS_COST_SLIDE, _ORD_SLIDE of Beal/beal_cone.ml).             *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_BODY_SLIDE_RULES,BEAL_CONE_BODY_SLIDE_INDUCT,
    BEAL_CONE_BODY_SLIDE_CASES = new_inductive_definition
 `(!X b. beal_cone_body (L:beal_pm) X b
         ==> beal_cone_body_slide L (t:real) X b b b) /\
  (!X b c e b' c' e'.
        beal_cone_body_slide L t X b c e /\
        beal_cone_body_slide L t X b' c' e'
        ==> beal_cone_body_slide L t X
              (beal_cone_body_add L X b b') (beal_cone_body_add L X c c')
              (beal_cone_body_add L X e e')) /\
  (!X Y b c e f.
        beal_cone_body_slide L t X b c e /\ (!y. y IN Y ==> f y IN X)
        ==> beal_cone_body_slide L t Y
              (beal_cone_body_comap L X Y b f) (beal_cone_body_comap L X Y c f)
              (beal_cone_body_comap L X Y e f)) /\
  (!X b c e a p.
        beal_cone_body_slide L t X b c e
        ==> beal_cone_body_slide L t X
              (beal_cone_body_shift L X b a) (beal_cone_body_shift L X c p)
              (beal_cone_body_shift L X e ((&1 - t) % a + t % p))) /\
  (!X J M0 M1 Mm (f:idx->idx->A) c0 c1 cm a p.
        FINITE J /\
        beal_cone_leg L X M0 /\ beal_cone_leg L X M1 /\ beal_cone_leg L X Mm /\
        (!i x. i IN J /\ x IN X
               ==> f i x IN ring_carrier (beal_cone_pm_ring L)) /\
        (!i. i IN J
             ==> c0 i IN ring_carrier (beal_cone_pm_ring L) /\
                 c1 i IN ring_carrier (beal_cone_pm_ring L) /\
                 cm i IN ring_carrier (beal_cone_pm_ring L) /\
                 ~(c0 i = ring_0 (beal_cone_pm_ring L)) /\
                 ~(c1 i = ring_0 (beal_cone_pm_ring L)) /\
                 ~(cm i = ring_0 (beal_cone_pm_ring L))) /\
        beal_cone_leg_gen L X M0 J
          (\i x. ring_mul (beal_cone_pm_ring L) (c0 i) (f i x)) /\
        beal_cone_leg_gen L X M1 J
          (\i x. ring_mul (beal_cone_pm_ring L) (c1 i) (f i x)) /\
        beal_cone_leg_gen L X Mm J
          (\i x. ring_mul (beal_cone_pm_ring L) (cm i) (f i x)) /\
        (!i. i IN J
             ==> lib_rlog(beal_cone_pm_av L (cm i)) =
                 (&1 - t) * lib_rlog(beal_cone_pm_av L (c0 i)) +
                 t * lib_rlog(beal_cone_pm_av L (c1 i)))
        ==> beal_cone_body_slide L t X
              (beal_cone_leg_at_site L X M0 a) (beal_cone_leg_at_site L X M1 p)
              (beal_cone_leg_at_site L X Mm ((&1 - t) % a + t % p)))`;;

(* The five rules *)
let [BEAL_CONE_BODY_SLIDE_REFL; BEAL_CONE_BODY_SLIDE_ADD;
     BEAL_CONE_BODY_SLIDE_COMAP; BEAL_CONE_BODY_SLIDE_SHIFT;
     BEAL_CONE_BODY_SLIDE_LEG] =
  map GEN_ALL (CONJUNCTS(SPEC_ALL BEAL_CONE_BODY_SLIDE_RULES));;

(* Lemma: a finite set of any type is the image of a finite set of idx.      *)
let BEAL_CONE_PRICE_FINITE_IDX = prove
 (`!J:B->bool.
        FINITE J
        ==> ?J' (d:idx->B).
                FINITE J' /\ (!j. j IN J' ==> d j IN J) /\
                (!i. i IN J ==> ?j. j IN J' /\ d j = i)`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_CONE_LEG_SPANS_ENUM) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `e:num->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`ixnums n`; `\j:idx. (e:num->B) (@i. Ixn i = j)`] THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_IN_IXNUMS]);;

(* The rule BEAL_CONE_BODY_SLIDE_LEG for generators indexed by a finite set  *)
(* J of ANY type (the rule above has J:idx->bool; the family is moved to a   *)
(* finite set of idx)                                                        *)
let BEAL_CONE_BODY_SLIDE_LEG_ANY = prove
 (`!(L:beal_pm) t X (J:B->bool) M0 M1 Mm f c0 c1 cm a p.
        FINITE J /\
        beal_cone_leg L X M0 /\ beal_cone_leg L X M1 /\ beal_cone_leg L X Mm /\
        (!i x. i IN J /\ x IN X
               ==> f i x IN ring_carrier (beal_cone_pm_ring L)) /\
        (!i. i IN J
             ==> c0 i IN ring_carrier (beal_cone_pm_ring L) /\
                 c1 i IN ring_carrier (beal_cone_pm_ring L) /\
                 cm i IN ring_carrier (beal_cone_pm_ring L) /\
                 ~(c0 i = ring_0 (beal_cone_pm_ring L)) /\
                 ~(c1 i = ring_0 (beal_cone_pm_ring L)) /\
                 ~(cm i = ring_0 (beal_cone_pm_ring L))) /\
        beal_cone_leg_gen L X M0 J
          (\i x. ring_mul (beal_cone_pm_ring L) (c0 i) (f i x)) /\
        beal_cone_leg_gen L X M1 J
          (\i x. ring_mul (beal_cone_pm_ring L) (c1 i) (f i x)) /\
        beal_cone_leg_gen L X Mm J
          (\i x. ring_mul (beal_cone_pm_ring L) (cm i) (f i x)) /\
        (!i. i IN J
             ==> lib_rlog(beal_cone_pm_av L (cm i)) =
                 (&1 - t) * lib_rlog(beal_cone_pm_av L (c0 i)) +
                 t * lib_rlog(beal_cone_pm_av L (c1 i)))
        ==> beal_cone_body_slide L t X
              (beal_cone_leg_at_site L X M0 a) (beal_cone_leg_at_site L X M1 p)
              (beal_cone_leg_at_site L X Mm ((&1 - t) % a + t % p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_CONE_PRICE_FINITE_IDX) THEN
  DISCH_THEN(X_CHOOSE_THEN `J':idx->bool` (X_CHOOSE_THEN `d:idx->B`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_LEG THEN
  MAP_EVERY EXISTS_TAC
   [`J':idx->bool`; `\j:idx. (f:B->idx->A) (d j)`; `\j:idx. (c0:B->A) (d j)`;
    `\j:idx. (c1:B->A) (d j)`; `\j:idx. (cm:B->A) (d j)`] THEN
  ASM_SMT_TAC[BEAL_CONE_LEG_GEN_REINDEX]);;

(* The arguments of a slide are bodies *)
let BEAL_CONE_BODY_SLIDE_BODY = prove
 (`!(L:beal_pm) t X b c e.
        beal_cone_price_model L /\ beal_cone_body_slide L t X b c e
        ==> beal_cone_body L X b /\ beal_cone_body L X c /\
            beal_cone_body L X e`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_CONE_BODY_SLIDE_INDUCT THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_COMAP; beal_cone_body_shift;
               BEAL_CONE_BODY_MAP; BEAL_CONE_LEG_AT_SITE]);;

let BEAL_CONE_BODY_SLIDE_TAP = prove
 (`!(L:beal_pm) t X (f:idx->B) a p.
        beal_cone_price_model L /\ FINITE X
        ==> beal_cone_body_slide L t X
              (beal_cone_body_tap L X a f) (beal_cone_body_tap L X p f)
              (beal_cone_body_tap L X ((&1 - t) % a + t % p) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:beal_pm`; `X:idx->bool`; `vec 0:real^2`; `f:idx->B`]
    BEAL_CONE_BODY_SHIFT_TAP) THEN
  ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_SLIDE_SHIFT; BEAL_CONE_BODY_SLIDE_REFL;
    BEAL_CONE_BODY_TAP]);;

let BEAL_CONE_BODY_SLIDE_SUM = prove
 (`!(L:beal_pm) t X (J:B->bool) b c e.
        beal_cone_price_model L /\ FINITE J /\
        (!i. i IN J ==> beal_cone_body_slide L t X (b i) (c i) (e i))
        ==> beal_cone_body_slide L t X
              (beal_cone_body_sum L X J b) (beal_cone_body_sum L X J c)
              (beal_cone_body_sum L X J e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_SUM_CLAUSES; BEAL_CONE_BODY_SLIDE_REFL;
     BEAL_CONE_BODY_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:B`; `J:B->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[BEAL_CONE_BODY_SLIDE_BODY;
    BEAL_CONE_BODY_SUM_CLAUSES;
    BEAL_CONE_BODY_SLIDE_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The batch: restrict a product power to the words in s.                    *)
(* ------------------------------------------------------------------------- *)

let beal_cone_body_batch = new_definition
 `beal_cone_body_batch (L:beal_pm) (X:idx->bool) (b:beal_body) (n:num)
                       (s:idx->bool) =
    beal_cone_body_sum L s {i:num | i < n}
      (\i. beal_cone_body_comap L X s b (\x. ixapp {i:num | i < n} x i))`;;

(* The batch is a body on s *)
let BEAL_CONE_BODY_BATCH = prove
 (`!(L:beal_pm) X b n s.
        beal_cone_price_model L /\ beal_cone_body L X b /\
        s SUBSET ixpow X n
        ==> beal_cone_body L s (beal_cone_body_batch L X b n s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_body_batch] THEN
  MATCH_MP_TAC BEAL_CONE_BODY_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_COMAP; TR_TENSOR_PRICE_POWER_IXPOW_APP]);;

(* Lemma: the finite sum of bodies depends on the values of the family on    *)
(* the index set only.                                                       *)
let BEAL_CONE_PRICE_SUM_CONGR = prove
 (`!(L:beal_pm) X (J:B->bool) v w.
        beal_cone_price_model L /\ (!j. j IN J ==> v j = w j)
        ==> beal_cone_body_sum L X J v = beal_cone_body_sum L X J w`,
  ASM_SMT_TAC[beal_cone_body_sum; beal_cone_body_monoid; BEAL_CONE_CSUM_EQ;
    BEAL_CONE_BODY_MONOID]);;

(* The body of the backs of a product presentation is the sum over the       *)
(* rows of the sums of the single rear taps at scale r                       *)
let BEAL_CONE_ROWS_VIEW_BACKS = prove
 (`!(L:beal_pm) X R r.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X
        ==> beal_cone_body_view L X (beal_cone_rows_backs R r) =
            beal_cone_body_sum L X (beal_cone_rows_index R)
              (\i. beal_cone_body_sum L X
                     (beal_cone_sector_rear (beal_cone_rows_tag R i))
                     (\a. beal_cone_body_tap L X (r % a)
                            (\x. ixapp (beal_cone_rows_index R)
                                       (beal_cone_rows_equiv R x) i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(beal_cone_rows_index R)` ASSUME_TAC THENL
   [ASM_MESON_TAC[beal_cone_rows]; ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_cone_rows_backs] THEN
  ABBREV_TAC
   `v = \i. rh_view_copies X (beal_cone_sector_rear (beal_cone_rows_tag R i))
              (\x. ixapp (beal_cone_rows_index R)
                         (beal_cone_rows_equiv R x) i)` THEN
  SUBGOAL_THEN `!i. rh_view_carrier ((v:idx->(real^2)view) i) = X`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN
    SIMP_TAC[RH_VIEW_REL_COPIES; BEAL_CONE_SECTOR_REAR_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_carrier
      (rh_view_join X (beal_cone_rows_index R) (v:idx->(real^2)view)) = X`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_JOIN] THEN SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_BODY_MAP_VIEW; BEAL_CONE_BODY_VIEW_JOIN;
    BEAL_CONE_BODY_SUM_MAP; BEAL_CONE_BODY_VIEW; BEAL_CONE_PRICE_SUM_CONGR;
    beal_cone_body_taps; BEAL_CONE_BODY_TAPS_EQ_SUM;
    BEAL_CONE_SECTOR_REAR_FINITE; BEAL_CONE_BODY_TAP;
      BEAL_CONE_BODY_MAP_TAP]);;

type_invention_error := false;;
