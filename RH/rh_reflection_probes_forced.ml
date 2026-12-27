(* ========================================================================= *)
(* Forced bounds, the depth semantics on genuine signals (used for cost). A  *)
(* world is based on the centered view of Tv and reaches all requests of     *)
(* the batch X within eps; a bound f is forced on a signal x if, in every    *)
(* sufficiently precise based world, a future extension reaches f to any     *)
(* given precision. Requests and held linear forms are forced                *)
(* (RH_PROBES_FORCED_REQUEST, RH_PROBES_FORCED_HOLDS); any finite set of     *)
(* split tasks (slots) can be filled in some future of every sufficiently    *)
(* precise based world (RH_PROBES_FILL_MANY).                                *)
(*                                                                           *)
(*   rh_probes_based q Tv X W eps         W is based on Tv and reaches the   *)
(*                                        requests of X within eps           *)
(*   rh_probes_forced q Tv X x f          the bound f is forced on x         *)
(*   rh_probes_slot q Tv X s              s is a slot                        *)
(*   rh_probes_slot_filled q s W y eps    y fills the slot s in W within eps *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_probes_future.ml,                              *)
(* RH/rh_reflection_probes_reach.ml, RH/rh_reflection_probes_batch.ml,       *)
(* RH/rh_label_holds.ml).                                                    *)
(* - The view is Tv:(real^2)view (T is a HOL constant); the labels are its   *)
(*   carrier, a set of idx; a signal is x:idx->int, in                       *)
(*   rh_probes_signal_ring q (rh_view_carrier Tv)                            *)
(*   (RH/rh_reflection_probes_depth.ml) where the typing matters; a batch    *)
(*   X is a set of pairs (signal, pl). Bose worlds are W:(int)rh_bose over   *)
(*   integer_mod_ring q whose label set is the carrier of Tv;                *)
(*   rh_probes_based includes this typing (and rh_bose, the validity), then  *)
(*   the order of the centered views and the reaches (for z IN X the signal  *)
(*   and the bound are                                                       *)
(*   rh_signal_c (integer_mod_ring q) (rh_bose_l W) (FST z) and              *)
(*   rh_pl_fun (SND z)).                                                     *)
(* - rh_probes_forced quantifies over all worlds W (Bose worlds have rows    *)
(*   in idx); the future extension is an existential over V (valid) and      *)
(*   e:idx->idx. The two precisions are eps and dl.                          *)
(* - A slot is the 4-tuple s = (x,f,left,right) of type                      *)
(*   (idx->int)#(real^2->real)#pl#pl with the predicate rh_probes_slot (x    *)
(*   in the signal ring, f forced on x, and one of left, right nonpositive   *)
(*   at each point); a finite set of slots is a FINITE set of such tuples    *)
(*   satisfying the predicate. rh_probes_slot_filled uses only the data of   *)
(*   s.                                                                      *)
(* - The carrier is finite, FINITE (rh_view_carrier Tv), in                  *)
(*   RH_PROBES_FORCED_HOLDS and RH_PROBES_FORCED_BOTTOM; the inner product   *)
(*   of s and P is s dot P; the bound zero is (\P. &0).                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_probes_future.ml";;
needs "RH/rh_reflection_probes_batch.ml";;
needs "RH/rh_label_holds.ml";;
needs "RH/rh_activation_holds.ml";;
needs "RH/rh_reflection_probes_depth.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: reaches lie in the signal ring; coefficients of a       *)
(* constant signal in the ring; over integer_mod_ring q a difference with a  *)
(* constant signal only sees the residues of its values; renaming constant   *)
(* signals; facts about future extensions.                                   *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_FORCED_REACH_IN = prove
 (`!(r:A ring) (W:(A)rh_bose) x f e.
        rh_bose r W /\ rh_probes_reach r W x f e
        ==> x IN ring_carrier (rh_bose_signals r W)`,
  ASM_SMT_TAC[rh_probes_reach; RING_0; RH_BOSE_READ_SIGNAL]);;

let RH_PROBES_FORCED_C_CARRIER = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (c:L->A) l.
        rh_signal_c r Ls c IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> c l IN ring_carrier r`,
  REWRITE_TAC[rh_signal_ring; rh_signal_c; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
              POLY_RING_CLAUSES; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RESTRICTION; ring_polynomial; ring_powerseries; poly_const]);;

let RH_PROBES_FORCED_SUB_C = prove
 (`!q (W:(int)rh_bose) (c:idx->int) y.
        ring_sub (rh_bose_signals (integer_mod_ring q) W)
                 (rh_signal_c (integer_mod_ring q) (rh_bose_l W) c) y =
        ring_sub (rh_bose_signals (integer_mod_ring q) W)
                 (rh_signal_c (integer_mod_ring q) (rh_bose_l W)
                    (\l. c l rem &q)) y`,
  REWRITE_TAC[rh_bose_signals; ring_sub; rh_signal_ring; PRODUCT_RING;
              POLY_RING_CLAUSES; rh_signal_c; poly_add; poly_neg; poly_const;
              INTEGER_MOD_RING] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN
  X_GEN_TAC `m:idx->num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let RH_PROBES_FORCED_RENAME_C = prove
 (`!(r:A ring) (W:(A)rh_bose) (V:(A)rh_bose) e (c:idx->A).
        rh_bose_embeds r W V e /\
        (!l. l IN rh_bose_l W ==> c l IN ring_carrier r)
        ==> rh_signal_rename r (rh_bose_l W) e (rh_signal_c r (rh_bose_l W) c) =
            rh_signal_c r (rh_bose_l V) c`,
  ASM_SIMP_TAC[rh_bose_embeds; RH_SIGNAL_RENAME_C]);;

let RH_PROBES_FORCED_FUTURE_FACTS = prove
 (`!(r:A ring) (W:(A)rh_bose) (V:(A)rh_bose) e.
        rh_bose r W /\ rh_probes_future r W V e
        ==> rh_bose r V /\ rh_bose_embeds r W V e /\
            rh_bose_l V = rh_bose_l W`,
  REWRITE_TAC[rh_probes_future] THEN
  MESON_TAC[RH_BOSE_PATH_BOSE; RH_BOSE_PATH_EMBEDS; RH_BOSE_PATH_L]);;

(* ------------------------------------------------------------------------- *)
(* Based worlds and forced bounds.                                           *)
(* ------------------------------------------------------------------------- *)

let rh_probes_based = new_definition
 `rh_probes_based (q:num) (Tv:(real^2)view) (X:((idx->int)#pl)->bool)
                  (W:(int)rh_bose) (eps:real) <=>
    rh_bose (integer_mod_ring q) W /\
    rh_bose_l W = rh_view_carrier Tv /\
    rh_view_le (rh_view_center Tv) (rh_view_center (rh_bose_label W)) /\
    (!z. z IN X
         ==> rh_probes_reach (integer_mod_ring q) W
               (rh_signal_c (integer_mod_ring q) (rh_bose_l W) (FST z))
               (rh_pl_fun (SND z)) eps)`;;

let rh_probes_forced = new_definition
 `rh_probes_forced (q:num) (Tv:(real^2)view) (X:((idx->int)#pl)->bool)
                   (x:idx->int) (f:real^2->real) <=>
    !dl. &0 < dl
         ==> ?eps. &0 < eps /\
                   !W. rh_probes_based q Tv X W eps
                       ==> ?V e. rh_bose (integer_mod_ring q) V /\
                                 rh_probes_future (integer_mod_ring q) W V e /\
                                 rh_probes_reach (integer_mod_ring q) V
                                   (rh_signal_c (integer_mod_ring q)
                                      (rh_bose_l V) x)
                                   f dl`;;

let RH_PROBES_BASED_RELAX = prove
 (`!q (Tv:(real^2)view) X (W:(int)rh_bose) eps dl.
        rh_probes_based q Tv X W eps /\ eps <= dl
        ==> rh_probes_based q Tv X W dl`,
  ASM_SMT_TAC[rh_probes_based; RH_PROBES_REACH_RELAX]);;

let RH_PROBES_BASED_FUTURE = prove
 (`!q (Tv:(real^2)view) X (W:(int)rh_bose) (V:(int)rh_bose) e eps.
        rh_probes_based q Tv X W eps /\
        rh_probes_future (integer_mod_ring q) W V e
        ==> rh_probes_based q Tv X V eps`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_probes_based] THEN
  ASM_SMT_TAC[RH_PROBES_FORCED_FUTURE_FACTS; RH_VIEW_LE_TRANS; rh_bose_embeds;
    RH_PROBES_FORCED_RENAME_C; RH_PROBES_FORCED_C_CARRIER; rh_bose_signals;
    RH_PROBES_REACH_RENAME; RH_PROBES_FORCED_REACH_IN]);;

let RH_PROBES_FORCED_MONO = prove
 (`!q (Tv:(real^2)view) X Y x f.
        rh_probes_forced q Tv X x f /\ X SUBSET Y
        ==> rh_probes_forced q Tv Y x f`,
  REWRITE_TAC[rh_probes_forced] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `dl:real`) THEN ASM_SMT_TAC[rh_probes_based]);;

let RH_PROBES_FORCED_REQUEST = prove
 (`!q (Tv:(real^2)view) X (x:idx->int) (f:pl).
        (x,f) IN X ==> rh_probes_forced q Tv X x (rh_pl_fun f)`,
  REWRITE_TAC[rh_probes_forced] THEN ASM_SMT_TAC[rh_probes_based;
    RH_PROBES_FUTURE_REFL]);;

let RH_PROBES_FORCED_HOLDS = prove
 (`!q (Tv:(real^2)view) X (x:idx->int) (s:real^2).
        FINITE (rh_view_carrier Tv) /\
        x IN ring_carrier (rh_probes_signal_ring q (rh_view_carrier Tv)) /\
        rh_view_holds (rh_view_center Tv) s x
        ==> rh_probes_forced q Tv X x (\P. s dot P)`,
  REWRITE_TAC[rh_probes_forced] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `dl:real` THEN ASM_SMT_TAC[rh_probes_based; RH_PROBES_FUTURE_REFL;
    rh_probes_signal_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
    RH_PROBES_REACH_GENUINE; RH_PAIR_PL_APPLY; RH_PAIR_MK_APPLY; RH_BOSE_READ_RULES;
    RH_BOSE_TAPS_HOLDS; RH_VIEW_HOLDS_MONO]);;

let RH_PROBES_FORCED_BOTTOM = prove
 (`!q (Tv:(real^2)view) X (x:idx->int).
        FINITE (rh_view_carrier Tv) /\
        x IN ring_carrier (rh_probes_signal_ring q (rh_view_carrier Tv))
        ==> rh_probes_forced q Tv X x (\P. &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `Tv:(real^2)view`; `X:((idx->int)#pl)->bool`;
                 `x:idx->int`; `vec 0:real^2`] RH_PROBES_FORCED_HOLDS) THEN
  ASM_REWRITE_TAC[RH_VIEW_HOLDS_ZERO; DOT_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* Slots and filling.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_probes_slot = new_definition
 `rh_probes_slot (q:num) (Tv:(real^2)view) (X:((idx->int)#pl)->bool)
                 (s:(idx->int)#(real^2->real)#pl#pl) <=>
    FST s IN ring_carrier (rh_probes_signal_ring q (rh_view_carrier Tv)) /\
    rh_probes_forced q Tv X (FST s) (FST (SND s)) /\
    (!P. min (rh_pl_fun (FST (SND (SND s))) P)
             (rh_pl_fun (SND (SND (SND s))) P) <= &0)`;;

let rh_probes_slot_filled = new_definition
 `rh_probes_slot_filled (q:num) (s:(idx->int)#(real^2->real)#pl#pl)
                        (W:(int)rh_bose) (y:idx->(idx->num)->int)
                        (eps:real) <=>
    rh_probes_reach (integer_mod_ring q) W y
      (\P. FST (SND s) P + rh_pl_fun (FST (SND (SND s))) P) eps /\
    rh_probes_reach (integer_mod_ring q) W
      (ring_sub (rh_bose_signals (integer_mod_ring q) W)
         (rh_signal_c (integer_mod_ring q) (rh_bose_l W) (FST s)) y)
      (\P. FST (SND s) P + rh_pl_fun (SND (SND (SND s))) P) eps`;;

let RH_PROBES_SLOT_FILLED_RELAX = prove
 (`!q (s:(idx->int)#(real^2->real)#pl#pl) (W:(int)rh_bose) y eps dl.
        rh_probes_slot_filled q s W y eps /\ eps <= dl
        ==> rh_probes_slot_filled q s W y dl`,
  REWRITE_TAC[rh_probes_slot_filled] THEN MESON_TAC[RH_PROBES_REACH_RELAX]);;

let RH_PROBES_SLOT_FILLED_RENAME = prove
 (`!q (s:(idx->int)#(real^2->real)#pl#pl) (W:(int)rh_bose) (V:(int)rh_bose)
    y e eps.
        rh_bose (integer_mod_ring q) W /\
        y IN ring_carrier (rh_bose_signals (integer_mod_ring q) W) /\
        rh_probes_slot_filled q s W y eps /\
        rh_probes_future (integer_mod_ring q) W V e
        ==> rh_probes_slot_filled q s V
              (rh_signal_rename (integer_mod_ring q) (rh_bose_l W) e y) eps`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_probes_slot_filled] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_REACH_RENAME; RH_PROBES_FORCED_FUTURE_FACTS];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[RH_PROBES_FORCED_SUB_C] THEN
  FIRST_X_ASSUM(MP_TAC o ONCE_REWRITE_RULE[RH_PROBES_FORCED_SUB_C] o
    check (fun th -> can (find_term (fun t -> is_const t &&
                                       fst(dest_const t) = "ring_sub"))
                         (concl th))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_signal_c (integer_mod_ring q) (rh_bose_l (V:(int)rh_bose))
       (\l. FST (s:(idx->int)#(real^2->real)#pl#pl) l rem &q) =
    rh_signal_rename (integer_mod_ring q) (rh_bose_l (W:(int)rh_bose))
      (e:idx->idx)
      (rh_signal_c (integer_mod_ring q) (rh_bose_l W)
         (\l. FST s l rem &q))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_FORCED_RENAME_C; INTEGER_MOD_RING_CARRIER_REM;
     RH_PROBES_FORCED_FUTURE_FACTS];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_PROBES_REACH_RENAME_HOM; RING_HOMOMORPHISM_SUB;
    RH_PROBES_REACH_RENAME; RING_SUB; rh_bose_signals;
    RH_ACTIVATION_HOLDS_SIGNAL_C_IN; INTEGER_MOD_RING_CARRIER_REM;
      RH_PROBES_FORCED_FUTURE_FACTS]);;

let RH_PROBES_FILL_MANY = prove
 (`!q (Tv:(real^2)view) X (sg:((idx->int)#(real^2->real)#pl#pl)->bool) dl.
        FINITE sg /\ (!s. s IN sg ==> rh_probes_slot q Tv X s) /\ &0 < dl
        ==> ?eps. &0 < eps /\
                  !W. rh_probes_based q Tv X W eps
                      ==> ?V e. rh_bose (integer_mod_ring q) V /\
                                rh_probes_future (integer_mod_ring q) W V e /\
                                !s. s IN sg
                                    ==> ?y. y IN ring_carrier
                                                 (rh_bose_signals
                                                    (integer_mod_ring q) V) /\
                                            rh_probes_slot_filled q s V y dl`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_FUTURE_REFL; rh_probes_based];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s0:(idx->int)#(real^2->real)#pl#pl`;
                       `sg:((idx->int)#(real^2->real)#pl#pl)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "slot") (LABEL_TAC "slots")) THEN
  X_GEN_TAC `dl:real` THEN DISCH_TAC THEN
  USE_THEN "slot" (STRIP_ASSUME_TAC o REWRITE_RULE[rh_probes_slot]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `dl / &2` o REWRITE_RULE[rh_probes_forced]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hf"))) THEN
  USE_THEN "slots" (fun sl -> USE_THEN "ih" (fun ih ->
    MP_TAC(SPEC `dl:real` (MP ih sl)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hall"))) THEN
  EXISTS_TAC `min e1 e2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `W:(int)rh_bose` THEN DISCH_TAC THEN
  USE_THEN "hf" (MP_TAC o SPEC `W:(int)rh_bose`) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[RH_PROBES_BASED_RELAX; REAL_MIN_MIN]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(int)rh_bose` (X_CHOOSE_THEN `e:idx->idx`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring q`; `V:(int)rh_bose`;
    `(rh_signal_c (integer_mod_ring q) (rh_bose_l (V:(int)rh_bose))
       (FST (s0:(idx->int)#(real^2->real)#pl#pl)):idx->(idx->num)->int)`;
    `FST(SND(s0:(idx->int)#(real^2->real)#pl#pl))`; `dl / &2`; `dl:real`;
    `FST(SND(SND(s0:(idx->int)#(real^2->real)#pl#pl)))`;
    `SND(SND(SND(s0:(idx->int)#(real^2->real)#pl#pl)))`]
    RH_PROBES_REACH_SPLIT) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RH_PROBES_FORCED_REACH_IN]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:(int)rh_bose` (X_CHOOSE_THEN `d:idx->idx`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `y:idx->(idx->num)->int` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `rh_probes_slot_filled q s0 (U:(int)rh_bose) y dl`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_probes_slot_filled] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `rh_signal_c (integer_mod_ring q) (rh_bose_l (U:(int)rh_bose))
        (FST (s0:(idx->int)#(real^2->real)#pl#pl)) =
      rh_signal_rename (integer_mod_ring q) (rh_bose_l (V:(int)rh_bose))
        (d:idx->idx)
        (rh_signal_c (integer_mod_ring q) (rh_bose_l V) (FST s0))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RH_PROBES_FORCED_RENAME_C; RH_PROBES_FORCED_C_CARRIER;
       rh_bose_signals; RH_PROBES_FORCED_REACH_IN; RH_PROBES_FORCED_FUTURE_FACTS];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_probes_future (integer_mod_ring q) W (U:(int)rh_bose)
      ((d:idx->idx) o (e:idx->idx))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_PROBES_FUTURE_TRANS; RH_PROBES_FORCED_REACH_IN]; ALL_TAC] THEN
  USE_THEN "hall" (MP_TAC o SPEC `U:(int)rh_bose`) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[RH_PROBES_BASED_FUTURE; RH_PROBES_BASED_RELAX; REAL_MIN_MIN;
     RH_PROBES_FORCED_REACH_IN];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Z:(int)rh_bose` (X_CHOOSE_THEN `g:idx->idx`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`Z:(int)rh_bose`; `(g:idx->idx) o (d:idx->idx) o (e:idx->idx)`] THEN
  ASM_SIMP_TAC[RH_PROBES_FUTURE_TRANS] THEN
  EXISTS_TAC `rh_signal_rename (integer_mod_ring q)
                (rh_bose_l (U:(int)rh_bose)) (g:idx->idx) y` THEN
  ASM_SMT_TAC[RH_PROBES_FORCED_FUTURE_FACTS; RING_HOMOMORPHISM_IN_CARRIER;
    RH_PROBES_REACH_RENAME_HOM; RH_PROBES_SLOT_FILLED_RENAME]);;
