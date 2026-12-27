(* ========================================================================= *)
(* A model for probe depth. The depth algebra is the polynomial algebra      *)
(* over the genuine signals with one indeterminate per split task (slot);    *)
(* worlds come with evaluations, valid for finitely many slots up to a       *)
(* precision; a claim can be realized if some finite set of slots and a      *)
(* precision suffice to realize it in a future world;                        *)
(* rh_probes_model_deep is starred forcing. On genuine signals it is         *)
(* exactly rh_probes_forced (RH_PROBES_MODEL_DEEP_C_IFF), every polynomial   *)
(* has depth 0 (RH_PROBES_MODEL_DEEP_BOTTOM), and the depth rules hold, so   *)
(* there is a depth model realizing exactly the forced bounds                *)
(* (RH_PROBES_EXISTS_DEPTH).                                                 *)
(*                                                                           *)
(*   rh_probes_model_poly q Tv X          the depth algebra                  *)
(*   rh_probes_model_eval q Tv X W ev     ev is an evaluation in the world W *)
(*   rh_probes_model_valid q Tv X W ev sg eps                                *)
(*                                        ev is valid for the slots sg up to *)
(*                                        the precision eps                  *)
(*   rh_probes_model_can q Tv X P         the claim P can be realized        *)
(*   rh_probes_model_deep q Tv X p f      starred forcing of f for p         *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_probes_forced.ml,                              *)
(* RH/rh_reflection_probes_depth.ml, the polynomials of                      *)
(* Library/ringtheory.ml).                                                   *)
(* - The depth algebra is the polynomial ring poly_ring over the signal      *)
(*   ring rh_probes_signal_ring q (rh_view_carrier Tv) in the variables s    *)
(*   with rh_probes_slot q Tv X s, the slots being 4-tuples                  *)
(*   (idx->int)#(real^2->real)#pl#pl; its elements have the type             *)
(*   ((idx->int)#(real^2->real)#pl#pl->num)->idx->int for every batch X.     *)
(*   The constants and the variables are poly_const and poly_var.            *)
(* - Evaluations are ring homomorphisms ev from the polynomial ring to       *)
(*   rh_bose_signals (integer_mod_ring q) W (a ring homomorphism between     *)
(*   algebras over Z/q is linear over Z/q); the world W is an argument.      *)
(* - A claim is a predicate on worlds with evaluations,                      *)
(*   P:(int)rh_bose->(poly->signal)->bool (poly and signal stand for the     *)
(*   types of the polynomials and of the signals of a world); the            *)
(*   evaluation in a future world is the composition of ev with              *)
(*   rh_signal_rename. The worlds are of type (int)rh_bose (rows in idx).    *)
(* - RH_PROBES_EXISTS_DEPTH: the depth model (rh_probes_depth of             *)
(*   RH/rh_reflection_probes_depth.ml) is on a fixed type, the type of the   *)
(*   polynomials above (the depth model of every batch lives on it, as       *)
(*   rh_probes_tariff of RH/rh_reflection_probes_tariff.ml requires). The    *)
(*   hypotheses are prime q, a FINITE nonempty carrier of Tv and             *)
(*   X IN rh_probes_batch q (rh_view_carrier Tv); the signals x are those    *)
(*   of the signal ring.                                                     *)
(* - The other lemmas (RH_PROBES_MODEL_VALID_RELAX, _VALID_FUTURE,           *)
(*   _VALID_OF_FILLED, _RENAME_COMP, _CAN_NOW, _CAN_IMP, _BOTH, the depth    *)
(*   rules RH_PROBES_MODEL_DEEP_ZERO, _DEEP_LOWER, _DEEP_MONO, _DEEP_SUP,    *)
(*   _DEEP_SMUL, _DEEP_ADD_SAME, _DEEP_ADD, _DEEP_FROB, _DEEP_MUL, _DEEP_X,  *)
(*   _DEEP_SPLIT) are internal to the proof.                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_probes_forced.ml";;
needs "RH/rh_reflection_probes_depth.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Polynomials over the signals in the slots, evaluations, validity.         *)
(* ------------------------------------------------------------------------- *)

let rh_probes_model_poly = new_definition
 `rh_probes_model_poly (q:num) (Tv:(real^2)view) (X:((idx->int)#pl)->bool) =
    poly_ring (rh_probes_signal_ring q (rh_view_carrier Tv))
      {s:(idx->int)#(real^2->real)#pl#pl | rh_probes_slot q Tv X s}`;;

let rh_probes_model_eval = new_definition
 `rh_probes_model_eval (q:num) (Tv:(real^2)view) (X:((idx->int)#pl)->bool)
      (W:(int)rh_bose)
      (ev:((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int)->
           idx->(idx->num)->int) <=>
    ring_homomorphism (rh_probes_model_poly q Tv X,
                       rh_bose_signals (integer_mod_ring q) W) ev`;;

let rh_probes_model_valid = new_definition
 `rh_probes_model_valid (q:num) (Tv:(real^2)view) (X:((idx->int)#pl)->bool)
      (W:(int)rh_bose)
      (ev:((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int)->
           idx->(idx->num)->int)
      (sg:((idx->int)#(real^2->real)#pl#pl)->bool) (eps:real) <=>
    rh_probes_based q Tv X W eps /\
    (!x. x IN ring_carrier (rh_probes_signal_ring q (rh_view_carrier Tv))
         ==> ev (poly_const (rh_probes_signal_ring q (rh_view_carrier Tv)) x) =
             rh_signal_c (integer_mod_ring q) (rh_bose_l W) x) /\
    (!s. s IN sg
         ==> rh_probes_slot_filled q s W
               (ev (poly_var (rh_probes_signal_ring q (rh_view_carrier Tv)) s))
               eps)`;;

(* ------------------------------------------------------------------------- *)
(* Realizable claims and starred forcing.                                    *)
(* ------------------------------------------------------------------------- *)

let rh_probes_model_can = new_definition
 `rh_probes_model_can (q:num) (Tv:(real^2)view) (X:((idx->int)#pl)->bool)
      (P:(int)rh_bose->
         (((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int)->
          idx->(idx->num)->int)->bool) <=>
    ?sg eps. FINITE sg /\ (!s. s IN sg ==> rh_probes_slot q Tv X s) /\
             &0 < eps /\
             !W ev. rh_probes_model_eval q Tv X W ev /\
                     rh_probes_model_valid q Tv X W ev sg eps
                     ==> ?V e. rh_bose (integer_mod_ring q) V /\
                               rh_probes_future (integer_mod_ring q) W V e /\
                               P V (rh_signal_rename (integer_mod_ring q)
                                      (rh_bose_l W) e o ev)`;;

let rh_probes_model_deep = new_definition
 `rh_probes_model_deep (q:num) (Tv:(real^2)view) (X:((idx->int)#pl)->bool)
      (p:(((idx->int)#(real^2->real)#pl#pl)->num)->idx->int)
      (f:real^2->real) <=>
    !dl. &0 < dl
         ==> rh_probes_model_can q Tv X
               (\W ev. rh_probes_reach (integer_mod_ring q) W (ev p) f dl)`;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: RH_PROBES_MODEL_REACH_LOWER, _REACH_SUP, _REACH_SMUL     *)
(* and _REACH_FROB; RH_PROBES_MODEL_VALID_RELAX, _VALID_FUTURE,              *)
(* _VALID_OF_FILLED, _RENAME_COMP, _CAN_NOW, _CAN_IMP (with the evaluation   *)
(* property of the composed evaluation) and _BOTH. Evaluations are ring      *)
(* homomorphisms on the carrier only, so compositions are compared on        *)
(* elements of the carrier.                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_MODEL_MAX_LMUL = prove
 (`!c a b. &0 <= c /\ max a (&0) <= b ==> max (c * a) (&0) <= c * b`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 <= a` THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= y ==> max x (&0) <= y`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[REAL_MUL_RNEG; REAL_LE_MUL]]);;

let RH_PROBES_MODEL_REACH_LOWER = prove
 (`!(r:A ring) (W:(A)rh_bose) x f g e.
        rh_probes_reach r W x f e /\ (!P. g P <= max (f P) (&0))
        ==> rh_probes_reach r W x g e`,
  ASM_SMT_TAC[rh_probes_reach]);;

let RH_PROBES_MODEL_REACH_SUP = prove
 (`!(r:A ring) (W:(A)rh_bose) x f g e.
        rh_probes_reach r W x f e /\ rh_probes_reach r W x g e
        ==> rh_probes_reach r W x (\P. max (f P) (g P)) e`,
  ASM_SMT_TAC[rh_probes_reach; RH_BOSE_READ_RULES; RH_PL_SUP_APPLY]);;

let RH_PROBES_MODEL_REACH_SMUL = prove
 (`!(r:A ring) (W:(A)rh_bose) x f e c.
        rh_bose r W /\ c IN ring_carrier r /\ rh_probes_reach r W x f e
        ==> rh_probes_reach r W
              (ring_mul (rh_bose_signals r W)
                 (rh_signal_c r (rh_bose_l W) (\l. c)) x) f e`,
  ASM_SMT_TAC[rh_probes_reach; RING_MUL_RZERO; rh_bose_signals;
    RH_ACTIVATION_HOLDS_SIGNAL_C_IN; RH_BOSE_READ_SMUL]);;

let RH_PROBES_MODEL_REACH_FROB = prove
 (`!(r:A ring) (W:(A)rh_bose) x (f:real^2->real) e p j.
        rh_bose r W /\ prime p /\ ring_char r = p /\
        rh_probes_reach r W x f e
        ==> rh_probes_reach r W (ring_pow (rh_bose_signals r W) x (p EXP j))
              (\P. &p pow j * f (inv(&p pow j) % P)) (&p pow j * e)`,
  REWRITE_TAC[rh_probes_reach] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[RING_POW_ZERO; EXP_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  DISJ2_TAC THEN EXISTS_TAC `rh_pl_rescale v (inv(&p pow j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_READ_FROB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `P:real^2` THEN
  REWRITE_TAC[RH_PL_RESCALE_APPLY; real_div; REAL_INV_INV] THEN
  SUBGOAL_THEN `&0 < &p pow j` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `b * c + c * e = c * (b + e)`; RH_PROBES_MODEL_MAX_LMUL;
    REAL_LT_IMP_LE]);;

let RH_PROBES_MODEL_EVAL_FUTURE = prove
 (`!q (Tv:(real^2)view) X (W:(int)rh_bose) (V:(int)rh_bose) e ev.
        rh_probes_model_eval q Tv X W ev /\ rh_bose (integer_mod_ring q) W /\
        rh_probes_future (integer_mod_ring q) W V e
        ==> rh_probes_model_eval q Tv X V
              (rh_signal_rename (integer_mod_ring q) (rh_bose_l W) e o ev)`,
  ASM_SMT_TAC[rh_probes_model_eval; RING_HOMOMORPHISM_COMPOSE; RH_PROBES_REACH_RENAME_HOM;
    RH_PROBES_FORCED_FUTURE_FACTS]);;

let RH_PROBES_MODEL_VALID_RELAX = prove
 (`!q (Tv:(real^2)view) X (W:(int)rh_bose) ev sg tg eps dl.
        rh_probes_model_valid q Tv X W ev sg eps /\ tg SUBSET sg /\ eps <= dl
        ==> rh_probes_model_valid q Tv X W ev tg dl`,
  REWRITE_TAC[rh_probes_model_valid; SUBSET] THEN
  MESON_TAC[RH_PROBES_BASED_RELAX; RH_PROBES_SLOT_FILLED_RELAX]);;

let RH_PROBES_MODEL_VALID_FUTURE = prove
 (`!q (Tv:(real^2)view) X (W:(int)rh_bose) (V:(int)rh_bose) e ev sg eps.
        rh_probes_model_valid q Tv X W ev sg eps /\
        rh_probes_future (integer_mod_ring q) W V e
        ==> rh_probes_model_valid q Tv X V
              (rh_signal_rename (integer_mod_ring q) (rh_bose_l W) e o ev)
              sg eps`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[rh_probes_model_valid; RH_PROBES_BASED_FUTURE; o_THM;
    RH_PROBES_FORCED_RENAME_C; rh_probes_signal_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
    rh_probes_based; RH_PROBES_FORCED_FUTURE_FACTS; RH_PROBES_SLOT_FILLED_RENAME;
    RH_PROBES_FORCED_REACH_IN; rh_probes_slot_filled]);;

let RH_PROBES_MODEL_VALID_OF_FILLED = prove
 (`!q (Tv:(real^2)view) X (W:(int)rh_bose) sg eps.
        rh_probes_based q Tv X W eps /\
        (!s. s IN sg
             ==> ?y. y IN ring_carrier
                          (rh_bose_signals (integer_mod_ring q) W) /\
                     rh_probes_slot_filled q s W y eps)
        ==> ?ev. rh_probes_model_eval q Tv X W ev /\
                 rh_probes_model_valid q Tv X W ev sg eps`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `z = \s:(idx->int)#(real^2->real)#pl#pl.
          if s IN sg
          then @y. y IN ring_carrier
                          (rh_bose_signals (integer_mod_ring q) W) /\
                   rh_probes_slot_filled q s W y eps
          else ring_0 (rh_bose_signals (integer_mod_ring q) (W:(int)rh_bose))` THEN
  EXISTS_TAC
   `poly_extend (rh_probes_signal_ring q (rh_view_carrier (Tv:(real^2)view)),
                 rh_bose_signals (integer_mod_ring q) (W:(int)rh_bose))
      (rh_signal_c (integer_mod_ring q) (rh_bose_l W))
      (z:(idx->int)#(real^2->real)#pl#pl->idx->(idx->num)->int)` THEN
  ASM_SMT_TAC[rh_probes_model_eval; rh_probes_model_poly; RING_HOMOMORPHISM_POLY_EXTEND;
    rh_probes_model_valid; POLY_EXTEND_CONST; POLY_EXTEND_VAR; rh_probes_signal_ring;
    rh_bose_signals; RH_SIGNAL_C; rh_probes_based; RING_0]);;

let RH_PROBES_MODEL_CAN_NOW = prove
 (`!q (Tv:(real^2)view) X P sg eps.
        FINITE sg /\ (!s. s IN sg ==> rh_probes_slot q Tv X s) /\ &0 < eps /\
        (!W ev. rh_probes_model_eval q Tv X W ev /\
                rh_probes_model_valid q Tv X W ev sg eps
                ==> P W ev)
        ==> rh_probes_model_can q Tv X P`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[rh_probes_model_can; rh_probes_model_valid;
    rh_probes_based; RH_PROBES_FUTURE_REFL; RH_PROBES_MODEL_EVAL_FUTURE;
    RH_PROBES_MODEL_VALID_FUTURE]);;

let RH_PROBES_MODEL_CAN_IMP = prove
 (`!q (Tv:(real^2)view) X P Q.
        rh_probes_model_can q Tv X P /\
        (!V ev. rh_bose (integer_mod_ring q) V /\
                rh_probes_model_eval q Tv X V ev /\ P V ev
                ==> Q V ev)
        ==> rh_probes_model_can q Tv X Q`,
  ASM_SMT_TAC[rh_probes_model_can; RH_PROBES_MODEL_EVAL_FUTURE; rh_probes_model_valid;
    rh_probes_based]);;

let RH_PROBES_MODEL_RENAME_COMP = prove
 (`!q (W:(int)rh_bose) (V:(int)rh_bose) (e:idx->idx) (d:idx->idx) y.
        rh_bose_l V = rh_bose_l W /\
        y IN ring_carrier (rh_bose_signals (integer_mod_ring q) W)
        ==> rh_signal_rename (integer_mod_ring q) (rh_bose_l W) (d o e) y =
            rh_signal_rename (integer_mod_ring q) (rh_bose_l V) d
              (rh_signal_rename (integer_mod_ring q) (rh_bose_l W) e y)`,
  ASM_SIMP_TAC[RH_SIGNAL_RENAME_RENAME; rh_bose_signals]);;

let RH_PROBES_MODEL_EVAL_IN = prove
 (`!q (Tv:(real^2)view) X (W:(int)rh_bose) ev p.
        rh_probes_model_eval q Tv X W ev /\
        p IN ring_carrier (rh_probes_model_poly q Tv X)
        ==> ev p IN ring_carrier (rh_bose_signals (integer_mod_ring q) W)`,
  ASM_SIMP_TAC[rh_probes_model_eval; RING_HOMOMORPHISM_IN_CARRIER]);;

let RH_PROBES_MODEL_BOTH = prove
 (`!q (Tv:(real^2)view) X p r f g dl.
        p IN ring_carrier (rh_probes_model_poly q Tv X) /\
        r IN ring_carrier (rh_probes_model_poly q Tv X) /\
        rh_probes_model_deep q Tv X p f /\ rh_probes_model_deep q Tv X r g /\
        &0 < dl
        ==> rh_probes_model_can q Tv X
              (\W ev. rh_probes_reach (integer_mod_ring q) W (ev p) f dl /\
                      rh_probes_reach (integer_mod_ring q) W (ev r) g dl)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_probes_model_deep] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (MP_TAC o SPEC `dl:real`)
      (CONJUNCTS_THEN2 (MP_TAC o SPEC `dl:real`) ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[rh_probes_model_can] THEN
  DISCH_THEN(X_CHOOSE_THEN `tg:((idx->int)#(real^2->real)#pl#pl)->bool`
    (X_CHOOSE_THEN `e2:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hr")))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:((idx->int)#(real^2->real)#pl#pl)->bool`
    (X_CHOOSE_THEN `e1:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hp")))))) THEN
  MAP_EVERY EXISTS_TAC
   [`(sg:((idx->int)#(real^2->real)#pl#pl)->bool) UNION tg`; `min e1 e2`] THEN
  ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; REAL_LT_MIN] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose (integer_mod_ring q) (W:(int)rh_bose)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_probes_model_valid; rh_probes_based]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_probes_model_valid q Tv X (W:(int)rh_bose) ev sg e1 /\
    rh_probes_model_valid q Tv X W ev tg e2`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_PROBES_MODEL_VALID_RELAX; SUBSET_UNION; REAL_MIN_MIN];
    ALL_TAC] THEN
  REMOVE_THEN "hp" (MP_TAC o SPEC_ALL) THEN ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(int)rh_bose` (X_CHOOSE_THEN `e:idx->idx`
    STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "hr" (MP_TAC o SPECL
   [`V:(int)rh_bose`;
    `rh_signal_rename (integer_mod_ring q) (rh_bose_l (W:(int)rh_bose))
       (e:idx->idx) o
     (ev:((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int)->
         idx->(idx->num)->int)`]) THEN
  ASM_SIMP_TAC[RH_PROBES_MODEL_EVAL_FUTURE; RH_PROBES_MODEL_VALID_FUTURE;
               o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:(int)rh_bose` (X_CHOOSE_THEN `d:idx->idx`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `W:(int)rh_bose`; `V:(int)rh_bose`;
                 `e:idx->idx`] RH_PROBES_FORCED_FUTURE_FACTS) THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `V:(int)rh_bose`; `U:(int)rh_bose`;
                 `d:idx->idx`] RH_PROBES_FORCED_FUTURE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`U:(int)rh_bose`; `(d:idx->idx) o (e:idx->idx)`] THEN
  ASM_SMT_TAC[RH_PROBES_MODEL_RENAME_COMP; RH_PROBES_MODEL_EVAL_IN; RH_PROBES_FUTURE_TRANS;
    RH_PROBES_REACH_RENAME; RH_PROBES_FORCED_REACH_IN]);;

let RH_PROBES_MODEL_RENAME_SIGNAL_C = prove
 (`!q (Tv:(real^2)view) (W:(int)rh_bose) (V:(int)rh_bose) e x.
        rh_bose (integer_mod_ring q) W /\
        rh_bose_l W = rh_view_carrier Tv /\
        rh_probes_future (integer_mod_ring q) W V e /\
        x IN ring_carrier (rh_probes_signal_ring q (rh_view_carrier Tv))
        ==> rh_signal_rename (integer_mod_ring q) (rh_bose_l W) e
              (rh_signal_c (integer_mod_ring q) (rh_bose_l W) x) =
            rh_signal_c (integer_mod_ring q) (rh_bose_l V) x`,
  ASM_SMT_TAC[RH_PROBES_FORCED_RENAME_C; RH_PROBES_FORCED_FUTURE_FACTS; rh_probes_signal_ring;
    PRODUCT_RING; IN_CARTESIAN_PRODUCT]);;

let RH_PROBES_MODEL_DEEP_C_IFF = prove
 (`!q (Tv:(real^2)view) X (x:idx->int) (f:real^2->real).
        x IN ring_carrier (rh_probes_signal_ring q (rh_view_carrier Tv))
        ==> (rh_probes_model_deep q Tv X
               (poly_const (rh_probes_signal_ring q (rh_view_carrier Tv)) x) f <=>
             rh_probes_forced q Tv X x f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_probes_model_deep; rh_probes_forced] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `dl:real` THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `dl:real`) THEN
    ASM_REWRITE_TAC[rh_probes_model_can] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:((idx->int)#(real^2->real)#pl#pl)->bool`
     (X_CHOOSE_THEN `eps:real`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hc")))))) THEN
    MP_TAC(ISPECL [`q:num`; `Tv:(real^2)view`; `X:((idx->int)#pl)->bool`;
                   `sg:((idx->int)#(real^2->real)#pl#pl)->bool`; `eps:real`]
      RH_PROBES_FILL_MANY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `eta_r:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hfill"))) THEN
    EXISTS_TAC `min eps eta_r` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    X_GEN_TAC `W:(int)rh_bose` THEN DISCH_TAC THEN
    REMOVE_THEN "hfill" (MP_TAC o SPEC `W:(int)rh_bose`) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[RH_PROBES_BASED_RELAX; REAL_MIN_MIN]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:(int)rh_bose` (X_CHOOSE_THEN `e:idx->idx`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`q:num`; `Tv:(real^2)view`; `X:((idx->int)#pl)->bool`;
                   `V:(int)rh_bose`;
                   `sg:((idx->int)#(real^2->real)#pl#pl)->bool`; `eps:real`]
      RH_PROBES_MODEL_VALID_OF_FILLED) THEN
    ASM_SMT_TAC[RH_PROBES_BASED_FUTURE; RH_PROBES_BASED_RELAX; REAL_MIN_MIN; o_THM;
      RH_PROBES_FUTURE_TRANS; rh_probes_model_valid; rh_probes_based;
      RH_PROBES_MODEL_RENAME_SIGNAL_C];
    FIRST_X_ASSUM(MP_TAC o SPEC `dl:real`) THEN ASM_SMT_TAC[rh_probes_model_can; FINITE_EMPTY;
      rh_probes_model_valid; rh_probes_based; o_THM; RH_PROBES_MODEL_RENAME_SIGNAL_C]]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the depth rules (RH_PROBES_MODEL_DEEP_ZERO,              *)
(* _DEEP_LOWER, _DEEP_MONO, _DEEP_SUP, _DEEP_ADD_SAME, _DEEP_ADD,            *)
(* _DEEP_SMUL, _DEEP_FROB, _DEEP_MUL, _DEEP_X, _DEEP_SPLIT) and the algebra  *)
(* facts of the polynomial ring (nontrivial, characteristic q).              *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_MODEL_RING_OF_INT = prove
 (`!q (V:(int)rh_bose) c.
        c IN ring_carrier (integer_mod_ring q)
        ==> ring_of_int (rh_bose_signals (integer_mod_ring q) V) c =
            rh_signal_c (integer_mod_ring q) (rh_bose_l V) (\l. c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `rh_bose_l (V:(int)rh_bose)`;
                 `rh_bose_x (V:(int)rh_bose)`] RH_SIGNAL_C) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; rh_bose_signals; rh_signal_c;
    RESTRICTION_EXTENSION; RING_HOMOMORPHISM_PRODUCT_PROJECTION;
    INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING_CARRIER_REM_EQ]);;

let RH_PROBES_MODEL_DEEP_ZERO = prove
 (`!q (Tv:(real^2)view) X f.
        rh_probes_model_deep q Tv X (ring_0 (rh_probes_model_poly q Tv X)) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_probes_model_deep] THEN
  ASM_SMT_TAC[RH_PROBES_MODEL_CAN_NOW; FINITE_EMPTY; rh_probes_model_eval; RING_HOMOMORPHISM_0;
    RH_PROBES_REACH_ZERO]);;

let RH_PROBES_MODEL_DEEP_LOWER = prove
 (`!q (Tv:(real^2)view) X p f g.
        rh_probes_model_deep q Tv X p f /\ (!P. g P <= max (f P) (&0))
        ==> rh_probes_model_deep q Tv X p g`,
  REWRITE_TAC[rh_probes_model_deep] THEN ASM_SMT_TAC[RH_PROBES_MODEL_CAN_IMP;
    RH_PROBES_MODEL_REACH_LOWER]);;

let RH_PROBES_MODEL_DEEP_MONO = prove
 (`!q (Tv:(real^2)view) X p f g.
        rh_probes_model_deep q Tv X p f /\ (!P. g P <= f P)
        ==> rh_probes_model_deep q Tv X p g`,
  ASM_SMT_TAC[RH_PROBES_MODEL_DEEP_LOWER]);;

let RH_PROBES_MODEL_DEEP_SUP = prove
 (`!q (Tv:(real^2)view) X p f g.
        p IN ring_carrier (rh_probes_model_poly q Tv X) /\
        rh_probes_model_deep q Tv X p f /\ rh_probes_model_deep q Tv X p g
        ==> rh_probes_model_deep q Tv X p (\P. max (f P) (g P))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_probes_model_deep] THEN
  ASM_SMT_TAC[RH_PROBES_MODEL_CAN_IMP; RH_PROBES_MODEL_BOTH; RH_PROBES_MODEL_REACH_SUP]);;

let RH_PROBES_MODEL_DEEP_ADD_SAME = prove
 (`!q (Tv:(real^2)view) X p r f.
        p IN ring_carrier (rh_probes_model_poly q Tv X) /\
        r IN ring_carrier (rh_probes_model_poly q Tv X) /\
        rh_probes_model_deep q Tv X p f /\ rh_probes_model_deep q Tv X r f
        ==> rh_probes_model_deep q Tv X
              (ring_add (rh_probes_model_poly q Tv X) p r) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_probes_model_deep] THEN
  ASM_SMT_TAC[RH_PROBES_MODEL_CAN_IMP; RH_PROBES_MODEL_BOTH; rh_probes_model_eval;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_IN_CARRIER; RH_PROBES_REACH_ADD_SAME]);;

let RH_PROBES_MODEL_DEEP_ADD = prove
 (`!q (Tv:(real^2)view) X p r f g.
        p IN ring_carrier (rh_probes_model_poly q Tv X) /\
        r IN ring_carrier (rh_probes_model_poly q Tv X) /\
        rh_probes_model_deep q Tv X p f /\ rh_probes_model_deep q Tv X r g
        ==> rh_probes_model_deep q Tv X
              (ring_add (rh_probes_model_poly q Tv X) p r)
              (\P. min (f P) (g P))`,
  ASM_SMT_TAC[RH_PROBES_MODEL_DEEP_ADD_SAME; RH_PROBES_MODEL_DEEP_MONO]);;

let RH_PROBES_MODEL_DEEP_SMUL = prove
 (`!q (Tv:(real^2)view) X p f c.
        p IN ring_carrier (rh_probes_model_poly q Tv X) /\
        rh_probes_model_deep q Tv X p f /\
        c IN ring_carrier (integer_mod_ring q)
        ==> rh_probes_model_deep q Tv X
              (ring_mul (rh_probes_model_poly q Tv X)
                 (ring_of_int (rh_probes_model_poly q Tv X) c) p) f`,
  REWRITE_TAC[rh_probes_model_deep] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_PROBES_MODEL_CAN_IMP THEN
  EXISTS_TAC `\W (ev:((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int)->
                     idx->(idx->num)->int).
                rh_probes_reach (integer_mod_ring q) W (ev p) f dl` THEN
  ASM_SIMP_TAC[rh_probes_model_eval] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_OF_INT; RING_HOMOMORPHISM_RING_OF_INT;
               RH_PROBES_MODEL_RING_OF_INT; RH_PROBES_MODEL_REACH_SMUL]);;

let RH_PROBES_MODEL_DEEP_FROB = prove
 (`!q (Tv:(real^2)view) X p f j.
        prime q /\ p IN ring_carrier (rh_probes_model_poly q Tv X) /\
        rh_probes_model_deep q Tv X p f
        ==> rh_probes_model_deep q Tv X
              (ring_pow (rh_probes_model_poly q Tv X) p (q EXP j))
              (\P. &q pow j * f (inv(&q pow j) % P))`,
  REWRITE_TAC[rh_probes_model_deep] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &q pow j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; PRIME_IMP_NZ; LT_NZ];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PROBES_MODEL_CAN_IMP THEN
  EXISTS_TAC `\W (ev:((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int)->
                     idx->(idx->num)->int).
                rh_probes_reach (integer_mod_ring q) W (ev p) f
                  (dl / &q pow j)` THEN
  ASM_SIMP_TAC[REAL_LT_DIV; rh_probes_model_eval] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POW] THEN
  SUBGOAL_THEN `dl = &q pow j * dl / &q pow j` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PROBES_MODEL_REACH_FROB; INTEGER_MOD_RING_CHAR]);;

let RH_PROBES_MODEL_DEEP_MUL = prove
 (`!q (Tv:(real^2)view) X p r f g k.
        p IN ring_carrier (rh_probes_model_poly q Tv X) /\
        r IN ring_carrier (rh_probes_model_poly q Tv X) /\
        rh_probes_model_deep q Tv X p f /\ rh_probes_model_deep q Tv X r g /\
        (!U V. k (U + V) <= f U + g V)
        ==> rh_probes_model_deep q Tv X
              (ring_mul (rh_probes_model_poly q Tv X) p r) k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_probes_model_deep] THEN
  X_GEN_TAC `dl:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `Tv:(real^2)view`; `X:((idx->int)#pl)->bool`;
                 `p:(((idx->int)#(real^2->real)#pl#pl)->num)->idx->int`;
                 `r:(((idx->int)#(real^2->real)#pl#pl)->num)->idx->int`;
                 `f:real^2->real`; `g:real^2->real`; `dl / &4`]
    RH_PROBES_MODEL_BOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[rh_probes_model_can] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(int)rh_bose` (X_CHOOSE_THEN `e:idx->idx`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `rh_bose (integer_mod_ring q) (W:(int)rh_bose)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_probes_model_valid; rh_probes_based]; ALL_TAC] THEN
  ABBREV_TAC
   `ev' = rh_signal_rename (integer_mod_ring q) (rh_bose_l (W:(int)rh_bose))
            (e:idx->idx) o
          (ev:((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int)->
              idx->(idx->num)->int)` THEN
  SUBGOAL_THEN `rh_probes_model_eval q Tv X (V:(int)rh_bose) ev'` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_MODEL_EVAL_FUTURE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `V:(int)rh_bose`;
                 `(ev':((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int)->
                        idx->(idx->num)->int) p`;
                 `(ev':((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int)->
                        idx->(idx->num)->int) r`;
                 `f:real^2->real`; `g:real^2->real`; `k:real^2->real`;
                 `dl / &4`; `dl:real`] RH_PROBES_REACH_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_PROBES_MODEL_EVAL_IN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:(int)rh_bose` (X_CHOOSE_THEN `d:idx->idx`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`U:(int)rh_bose`; `(d:idx->idx) o (e:idx->idx)`] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `W:(int)rh_bose`; `V:(int)rh_bose`;
                 `e:idx->idx`] RH_PROBES_FORCED_FUTURE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_PROBES_FUTURE_TRANS; o_THM] THEN
  SUBGOAL_THEN
   `ev (ring_mul (rh_probes_model_poly q Tv X) p r) IN
    ring_carrier (rh_bose_signals (integer_mod_ring q) (W:(int)rh_bose))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_PROBES_MODEL_EVAL_IN; RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PROBES_MODEL_RENAME_COMP] THEN
  ASM_SMT_TAC[rh_probes_model_eval; RING_HOMOMORPHISM_MUL; o_THM]);;

let RH_PROBES_MODEL_DEEP_X = prove
 (`!q (Tv:(real^2)view) X (s:(idx->int)#(real^2->real)#pl#pl).
        rh_probes_slot q Tv X s
        ==> rh_probes_model_deep q Tv X
              (poly_var (rh_probes_signal_ring q (rh_view_carrier Tv)) s)
              (\P. FST (SND s) P + rh_pl_fun (FST (SND (SND s))) P) /\
            rh_probes_model_deep q Tv X
              (ring_sub (rh_probes_model_poly q Tv X)
                 (poly_const (rh_probes_signal_ring q (rh_view_carrier Tv))
                    (FST s))
                 (poly_var (rh_probes_signal_ring q (rh_view_carrier Tv)) s))
              (\P. FST (SND s) P + rh_pl_fun (SND (SND (SND s))) P)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_probes_model_deep] THEN
  X_GEN_TAC `dl:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_PROBES_MODEL_CAN_NOW THEN
  MAP_EVERY EXISTS_TAC [`{s:(idx->int)#(real^2->real)#pl#pl}`; `dl:real`] THEN
  ASM_SMT_TAC[FINITE_SING; rh_probes_model_valid; rh_probes_slot_filled; rh_probes_slot;
    rh_probes_model_eval; rh_probes_model_poly; POLY_CONST; POLY_VAR; RING_HOMOMORPHISM_SUB]);;

let RH_PROBES_MODEL_DEEP_SPLIT = prove
 (`!q (Tv:(real^2)view) X x f (g:pl) (h:pl).
        x IN ring_carrier (rh_probes_signal_ring q (rh_view_carrier Tv)) /\
        rh_probes_model_deep q Tv X
          (poly_const (rh_probes_signal_ring q (rh_view_carrier Tv)) x) f /\
        (!P. min (rh_pl_fun g P) (rh_pl_fun h P) <= &0)
        ==> ?y. y IN ring_carrier (rh_probes_model_poly q Tv X) /\
                rh_probes_model_deep q Tv X y (\P. f P + rh_pl_fun g P) /\
                rh_probes_model_deep q Tv X
                  (ring_sub (rh_probes_model_poly q Tv X)
                     (poly_const (rh_probes_signal_ring q (rh_view_carrier Tv))
                        x) y)
                  (\P. f P + rh_pl_fun h P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_probes_slot q Tv X ((x:idx->int),(f:real^2->real),(g:pl),(h:pl))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_probes_slot; RH_PROBES_MODEL_DEEP_C_IFF];
    ALL_TAC] THEN
  EXISTS_TAC `poly_var (rh_probes_signal_ring q (rh_view_carrier (Tv:(real^2)view)))
                ((x:idx->int),(f:real^2->real),(g:pl),(h:pl))` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[rh_probes_model_poly; POLY_VAR; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `Tv:(real^2)view`; `X:((idx->int)#pl)->bool`;
                 `(x:idx->int),(f:real^2->real),(g:pl),(h:pl)`]
    RH_PROBES_MODEL_DEEP_X) THEN
  ASM_REWRITE_TAC[]);;

let RH_PROBES_MODEL_NONTRIVIAL = prove
 (`!q (Tv:(real^2)view) X.
        prime q /\ ~(rh_view_carrier Tv = {})
        ==> ~(ring_1 (rh_probes_model_poly q Tv X) =
              ring_0 (rh_probes_model_poly q Tv X))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_probes_model_poly; POLY_RING_CLAUSES; poly_1; poly_0;
              poly_const] THEN
  DISCH_THEN(MP_TAC o C AP_THM
    `monomial_1:((idx->int)#(real^2->real)#pl#pl)->num`) THEN
  REWRITE_TAC[rh_probes_signal_ring; PRODUCT_RING] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `e:idx` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  ASM_SMT_TAC[RESTRICTION; INTEGER_MOD_RING; INT_REM_EQ_SELF; PRIME_GE_2]);;

let RH_PROBES_MODEL_CHAR = prove
 (`!q (Tv:(real^2)view) X.
        ring_of_num (rh_probes_model_poly q Tv X) q =
        ring_0 (rh_probes_model_poly q Tv X)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_probes_model_poly; RING_OF_NUM_POLY_RING; POLY_RING_CLAUSES;
              poly_0] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `rh_view_carrier (Tv:(real^2)view)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; rh_probes_signal_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT; IN];
    ASM_SIMP_TAC[rh_probes_signal_ring; PRODUCT_RING; RESTRICTION_IN_EXTENSIONAL];
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\e:idx. integer_mod_ring q`;
                   `rh_view_carrier (Tv:(real^2)view)`; `e:idx`]
      RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `q:num` o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_SIMP_TAC[rh_probes_signal_ring; PRODUCT_RING; RESTRICTION; INTEGER_MOD_RING_OF_NUM;
      INTEGER_MOD_RING; INT_REM_REFL]]);;

let RH_PROBES_MODEL_DEEP_BOTTOM = prove
 (`!q (Tv:(real^2)view) X
    (p:(((idx->int)#(real^2->real)#pl#pl)->num)->idx->int).
        FINITE (rh_view_carrier Tv) /\
        p IN ring_carrier (rh_probes_model_poly q Tv X)
        ==> rh_probes_model_deep q Tv X p (\P. &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rh_probes_signal_ring q (rh_view_carrier (Tv:(real^2)view))`;
    `{s:(idx->int)#(real^2->real)#pl#pl | rh_probes_slot q Tv X s}`;
    `\p:(((idx->int)#(real^2->real)#pl#pl)->num)->idx->int.
        rh_probes_model_deep q Tv X p (\P. &0)`]
    POLY_RING_INDUCT_STRONG) THEN
  ASM_SMT_TAC[rh_probes_model_poly; RH_PROBES_MODEL_DEEP_C_IFF; RH_PROBES_FORCED_BOTTOM;
    RH_PROBES_MODEL_DEEP_LOWER; RH_PROBES_MODEL_DEEP_X;
    RH_PROBES_MODEL_DEEP_ADD_SAME; RH_PROBES_MODEL_DEEP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The depth model.                                                          *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_EXISTS_DEPTH = prove
 (`!q (Tv:(real^2)view) X.
        prime q /\ FINITE (rh_view_carrier Tv) /\
        ~(rh_view_carrier Tv = {}) /\
        X IN rh_probes_batch q (rh_view_carrier Tv)
        ==> ?(r:((((idx->int)#(real^2->real)#pl#pl)->num)->idx->int) ring)
             iota has.
              rh_probes_depth q (rh_view_carrier Tv) r iota has /\
              !x f. x IN ring_carrier
                           (rh_probes_signal_ring q (rh_view_carrier Tv))
                    ==> (has (iota x) f <=> rh_probes_forced q Tv X x f)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`rh_probes_model_poly q Tv X`;
    `poly_const (rh_probes_signal_ring q (rh_view_carrier (Tv:(real^2)view)))
       :(idx->int)->(((idx->int)#(real^2->real)#pl#pl)->num)->idx->int`;
    `rh_probes_model_deep q Tv X`] THEN
  ASM_SIMP_TAC[RH_PROBES_MODEL_DEEP_C_IFF; rh_probes_depth; RH_PROBES_MODEL_NONTRIVIAL;
    RH_PROBES_MODEL_CHAR; RH_PROBES_MODEL_DEEP_ZERO; RH_PROBES_MODEL_DEEP_BOTTOM;
    RH_PROBES_MODEL_DEEP_SUP; RH_PROBES_MODEL_DEEP_ADD; RH_PROBES_MODEL_DEEP_SMUL;
    RH_PROBES_MODEL_DEEP_FROB; RH_PROBES_MODEL_DEEP_SPLIT; rh_probes_model_poly;
    RING_HOMOMORPHISM_POLY_CONST] THEN
  REWRITE_TAC[GSYM rh_probes_model_poly] THEN
  MESON_TAC[RH_PROBES_MODEL_DEEP_MONO; RH_PROBES_MODEL_DEEP_MUL]);;
