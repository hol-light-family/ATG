(* ========================================================================= *)
(* Strips of high energy on a band and the area lost by a tilt; the charge   *)
(* of a coefficient and the sum of pair contacts of a family of slots;       *)
(* several jets aligned under a single profile (joint), their loss under a   *)
(* scalar and their joint capacity on a high enough profile.                 *)
(*                                                                           *)
(*   beal_jets_strip_high g D t    g is supported on the band D with at      *)
(*                                 least the energy t there                  *)
(*     BEAL_JETS_STRIP_HIGH_MONO, BEAL_JETS_STRIP_TILT_ENERGY,               *)
(*     BEAL_JETS_STRIP_HIGH_TILT, BEAL_JETS_STRIP_ON_AREA_EQ, _ON_AREA_SUB,  *)
(*     BEAL_JETS_STRIP_AREA_SUB_TILT_LE, _AREA_SUB_TILT_EQ                   *)
(*   beal_jets_prism_charge p av P j S sg a                                  *)
(*                                 the charge of the coefficient a           *)
(*     BEAL_JETS_PRISM_CHARGE_NONNEG                                         *)
(*   beal_jets_prism_contacts p av P lt S sg                                 *)
(*                                 the sum of pair contacts (lt: the order   *)
(*                                 of the index type)                        *)
(*     BEAL_JETS_PRISM_CONTACTS_NONNEG, _CONTACTS_EMPTY, _CONTACTS_INSERT,   *)
(*     _CONTACTS_CHARGE                                                      *)
(*   beal_jets_frame_joint L k P b tt si j S sg g                            *)
(*                                 several jets aligned under a single       *)
(*                                 profile (BEAL_JETS_FRAME_JOINT: a bounded *)
(*                                 probe)                                    *)
(*     BEAL_JETS_FRAME_JOINT_LE, _STABLE_JOINT, _LOSS_JET_LE,                *)
(*     _LOSS_JOINT_LE, _EXISTS_COMPLEMENT, _LOSS_JOINT_OF, _PEEL,            *)
(*     _CAP_JOINT, _CAP_STAR_JOINT                                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The index type of the family of slots is a type variable J; the index   *)
(*   set is S:J->bool with FINITE S; the slots are sg:J->num#(K->complex)    *)
(*   with !i. i IN S ==> sg i IN beal_jets_slot k; that sg is injective on   *)
(*   S is written out; the supremum of a finite family of bounded probes is  *)
(*   beal_pc_b_probe_fsup.                                                   *)
(* - THE ORDER of the index type is a relation lt:J->J->bool, an explicit    *)
(*   argument of beal_jets_prism_contacts, with the hypothesis               *)
(*   beal_jets_linear_order S lt of Beal/beal_jets_prism.ml (a strict linear *)
(*   order ON THE SET where it is used: on S for BEAL_JETS_FRAME_CAP_JOINT   *)
(*   and _CAP_STAR_JOINT, on x INSERT S for BEAL_JETS_PRISM_CONTACTS_INSERT  *)
(*   and _CONTACTS_CHARGE; a linear order on a set restricts to its          *)
(*   subsets), the same predicate as in BEAL_JETS_PRISM_CONTACT_DISCR. The   *)
(*   indices below i are {l | l IN S /\ lt l i}.                             *)
(* - beal_jets_prism_charge and beal_jets_prism_contacts take p av P as      *)
(*   beal_jets_prism_w does.                                                 *)
(* - Integrals over a band: beal_meas_integral_on beal_prof_log_haar         *)
(*   (beal_band_set D); the width of the band is beal_band_width D.          *)
(* - Frames: the block of hypotheses of Beal/beal_jet_bounds_curved.ml.      *)
(* - BEAL_JETS_STRIP_HIGH_MONO, BEAL_JETS_STRIP_TILT_ENERGY,                 *)
(*   BEAL_JETS_PRISM_CONTACTS_EMPTY are facts about functions and sums and   *)
(*   have no typing hypothesis; BEAL_JETS_STRIP_HIGH_TILT and the area       *)
(*   lemmas have beal_jets_strip b g.                                        *)
(* - BEAL_JETS_FRAME_EXISTS_COMPLEMENT: the c that exists is in the ring     *)
(*   and the last conjunct quantifies over strips;                           *)
(*   BEAL_JETS_FRAME_LOSS_JOINT_OF: the hypothesis on the capacity           *)
(*   quantifies over strips.                                                 *)
(* - BEAL_JETS_FRAME_PEEL: FINITE S and the typing of the slots of           *)
(*   x INSERT S.                                                             *)
(* Inputs: Beal/beal_jet_bounds_jet.ml (jets; through it frames, strips      *)
(* and the prism with beal_jets_linear_order).                               *)
(* Proofs. BEAL_JETS_FRAME_CAP_JOINT is an induction on the number of slots  *)
(* that splits off the least index. Lemmas: BEAL_JB_ALIGNED_ON_INTEGRAL (a   *)
(* strip supported on a band is integrable on the band against               *)
(* beal_prof_log_haar, with integral its area), BEAL_JB_ALIGNED_TILT_ON      *)
(* (the tilt of such a strip: a strip on the band, the difference            *)
(* integrable), BEAL_JB_ALIGNED_MIN (a finite nonempty set with a strict     *)
(* linear order has a least element), BEAL_JB_ALIGNED_CAP_JOINT_SIZE         *)
(* (BEAL_JETS_FRAME_CAP_JOINT for the sets of a given size), and the OCaml   *)
(* helper beal_jb_aligned_spec (a frame statement at the frame of the        *)
(* goal).                                                                    *)
(* Arithmetic priority: real. The natural-number binder j is annotated; p    *)
(* is fixed by the predicates.                                               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_jet.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Strips of high energy.                                                    *)
(* ------------------------------------------------------------------------- *)

(* Supported on the band with at least the given energy there                *)
let beal_jets_strip_high = new_definition
 `beal_jets_strip_high (g:real->real) (D:beal_band) (t:real) <=>
    beal_jets_strip_on g D /\
    (!r. r IN beal_band_set D ==> t <= r * g r)`;;

let BEAL_JETS_STRIP_HIGH_MONO = prove
 (`!g D t v. beal_jets_strip_high g D t /\ v <= t
             ==> beal_jets_strip_high g D v`,
  REWRITE_TAC[beal_jets_strip_high] THEN MESON_TAC[REAL_LE_TRANS]);;

let BEAL_JETS_STRIP_TILT_ENERGY = prove
 (`!g t r. &0 <= t /\ &0 < r
           ==> r * beal_jets_strip_tilt g t r = max (&0) (r * g r - t)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_JETS_STRIP_TILT_APPLY] THEN
  SUBGOAL_THEN `r * (g:real->real) r - t = r * (g r - t / r)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[real_max; REAL_LE_MUL_EQ]);;

let BEAL_JETS_STRIP_HIGH_TILT = prove
 (`!b g D t v.
        beal_jets_strip b g /\ beal_jets_strip_high g D (v + t) /\ &0 <= t
        ==> beal_jets_strip_high (beal_jets_strip_tilt g t) D v`,
  REWRITE_TAC[beal_jets_strip_high] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_STRIP_ON_OF_LE THEN
    MAP_EVERY EXISTS_TAC [`b:beal_budget`; `g:real->real`] THEN
    ASM_MESON_TAC[BEAL_JETS_STRIP_TILT; BEAL_JETS_STRIP_TILT_LE];
    ASM_SMT_TAC[BEAL_BAND_MEM_POS; BEAL_JETS_STRIP_TILT_ENERGY]]);;

(* a strip supported on a band: integrable on the band, with the integral   *)
(* over the band equal to the area                                           *)
let BEAL_JB_ALIGNED_ON_INTEGRAL = prove
 (`!b g D.
        beal_jets_strip b g /\ beal_jets_strip_on g D
        ==> beal_meas_integrable_on beal_prof_log_haar (beal_band_set D) g /\
            beal_meas_integral_on beal_prof_log_haar (beal_band_set D) g =
            beal_jets_strip_area g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_STRIP_INTEGRAL) THEN
  MP_TAC(ISPECL
   [`beal_prof_log_haar`; `beal_band_set D`; `(:real)`; `g:real->real`]
   BEAL_MEAS_INTEGRAL_RESTRICT) THEN
  SUBGOAL_THEN
   `(\r. if r IN beal_band_set D then (g:real->real) r else &0) = g`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_jets_strip_on];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTER_UNIV; beal_jets_strip_area]);;

let BEAL_JETS_STRIP_ON_AREA_EQ = prove
 (`!b g D.
        beal_jets_strip b g /\ beal_jets_strip_on g D
        ==> beal_jets_strip_area g =
            beal_meas_integral_on beal_prof_log_haar (beal_band_set D) g`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_JB_ALIGNED_ON_INTEGRAL]);;

let BEAL_JETS_STRIP_ON_AREA_SUB = prove
 (`!b f g D.
        beal_jets_strip b f /\ beal_jets_strip b g /\
        beal_jets_strip_on g D /\ beal_jets_strip_on f D
        ==> beal_jets_strip_area g - beal_jets_strip_area f =
            beal_meas_integral_on beal_prof_log_haar (beal_band_set D)
              (\r. g r - f r)`,
  ASM_SMT_TAC[BEAL_JB_ALIGNED_ON_INTEGRAL; BEAL_MEAS_INTEGRAL_SUB]);;

(* the tilt of a strip supported on a band is supported there, and the      *)
(* difference is integrable on the band                                      *)
let BEAL_JB_ALIGNED_TILT_ON = prove
 (`!b g D t.
        beal_jets_strip b g /\ beal_jets_strip_on g D
        ==> beal_jets_strip b (beal_jets_strip_tilt g t) /\
            beal_jets_strip_on (beal_jets_strip_tilt g t) D /\
            beal_meas_integrable_on beal_prof_log_haar (beal_band_set D)
              (\r. g r - beal_jets_strip_tilt g t r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_STRIP_TILT];
    DISCH_TAC THEN MATCH_MP_TAC BEAL_JETS_STRIP_ON_OF_LE THEN
    MAP_EVERY EXISTS_TAC [`b:beal_budget`; `g:real->real`] THEN
    ASM_MESON_TAC[BEAL_JETS_STRIP_TILT_LE];
    ASM_SMT_TAC[BEAL_MEAS_INTEGRABLE_SUB; BEAL_JB_ALIGNED_ON_INTEGRAL]]);;

let BEAL_JETS_STRIP_AREA_SUB_TILT_LE = prove
 (`!b g D t.
        beal_jets_strip b g /\ beal_jets_strip_on g D /\ &0 <= t
        ==> beal_jets_strip_area g - beal_jets_strip_area (beal_jets_strip_tilt g t) <=
            t * beal_band_width D`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[BEAL_JB_ALIGNED_TILT_ON; BEAL_JETS_STRIP_ON_AREA_SUB; BEAL_MEAS_INTEGRAL_CMUL;
    BEAL_BAND_INTEGRAL_INV; BEAL_MEAS_INTEGRAL_MONO_AE; BEAL_PROF_LOG_HAAR_MEAS;
    BEAL_MEAS_INTEGRABLE_CMUL; BEAL_BAND_INTEGRABLE_INV; BEAL_MEAS_AE_OF_FORALL;
    BEAL_BAND_MEM_POS; BEAL_JETS_STRIP_TILT_APPLY]);;

let BEAL_JETS_STRIP_AREA_SUB_TILT_EQ = prove
 (`!b g D t.
        beal_jets_strip b g /\ beal_jets_strip_high g D t /\ &0 <= t
        ==> beal_jets_strip_area g - beal_jets_strip_area (beal_jets_strip_tilt g t) =
            t * beal_band_width D`,
  ASM_SMT_TAC[beal_jets_strip_high; BEAL_JB_ALIGNED_TILT_ON; BEAL_JETS_STRIP_ON_AREA_SUB;
    BEAL_MEAS_INTEGRAL_CMUL; BEAL_BAND_INTEGRAL_INV; BEAL_MEAS_INTEGRAL_CONGR;
    BEAL_BAND_MEM_POS; BEAL_JETS_STRIP_TILT_APPLY; REAL_LE_LDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Charges and contacts.                                                     *)
(* ------------------------------------------------------------------------- *)

(* The charge: loss parameter associated with a coefficient *)
let beal_jets_prism_charge = new_definition
 `beal_jets_prism_charge (p:num) (av:complex->real) (P:beal_prism) (j:num)
                         (S:J->bool) (sg:J->num#(K->complex)) (a:R) =
    &j * sum S (\i. beal_jets_prism_w p av P (sg i) a)`;;

let BEAL_JETS_PRISM_CHARGE_NONNEG = prove
 (`!(k:K ring) p av (P:beal_prism) (j:num) (S:J->bool) sg a.
        beal_jets_prism k p av P /\ FINITE S /\
        (!i. i IN S ==> sg i IN beal_jets_slot k) /\
        a IN ring_carrier (beal_jets_prism_ring P)
        ==> &0 <= beal_jets_prism_charge p av P j S sg a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_prism_charge] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:J` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_W_NONNEG THEN EXISTS_TAC `k:K ring` THEN
  ASM_SIMP_TAC[]);;

(* Sum of pair contacts (the order indicates where to evaluate)              *)
let beal_jets_prism_contacts = new_definition
 `beal_jets_prism_contacts (p:num) (av:complex->real) (P:beal_prism)
                           (lt:J->J->bool) (S:J->bool)
                           (sg:J->num#(K->complex)) =
    sum S (\i. sum {l | l IN S /\ lt l i}
                   (\l. beal_jets_prism_w p av P (sg i)
                          (beal_jets_prism_eta P (sg l))))`;;

let BEAL_JETS_PRISM_CONTACTS_NONNEG = prove
 (`!(k:K ring) p av (P:beal_prism) lt (S:J->bool) sg.
        beal_jets_prism k p av P /\ FINITE S /\
        (!i. i IN S ==> sg i IN beal_jets_slot k)
        ==> &0 <= beal_jets_prism_contacts p av P lt S sg`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_prism_contacts] THEN
  MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:J` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUM_POS_LE THEN
  X_GEN_TAC `l:J` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_PRISM_W_NONNEG THEN EXISTS_TAC `k:K ring` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC BEAL_JETS_PRISM_ETA THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`; `av:complex->real`] THEN
  ASM_SIMP_TAC[]);;

let BEAL_JETS_PRISM_CONTACTS_EMPTY = prove
 (`!(p:num) av (P:beal_prism) (lt:J->J->bool) sg.
        beal_jets_prism_contacts p av P lt {} sg = &0`,
  REWRITE_TAC[beal_jets_prism_contacts; SUM_CLAUSES]);;

let BEAL_JETS_PRISM_CONTACTS_INSERT = prove
 (`!(k:K ring) p av (P:beal_prism) lt (S:J->bool) sg x.
        beal_jets_prism k p av P /\ FINITE S /\
        (!i. i IN x INSERT S ==> sg i IN beal_jets_slot k) /\
        beal_jets_linear_order (x INSERT S) lt /\
        (!i. i IN S ==> lt x i)
        ==> beal_jets_prism_contacts p av P lt (x INSERT S) sg =
            beal_jets_prism_contacts p av P lt S sg +
            sum S (\i. (beal_jets_prism_w p av P (sg i) (beal_jets_prism_eta P (sg x))))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [beal_jets_linear_order]) THEN
  SUBGOAL_THEN `~((x:J) IN S)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN `!l:J. l IN x INSERT S ==> ~((lt:J->J->bool) l x)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_jets_prism_contacts; SUM_CLAUSES] THEN
  SUBGOAL_THEN `{l:J | l IN x INSERT S /\ (lt:J->J->bool) l x} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES; REAL_ADD_LID; GSYM SUM_ADD] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{l:J | l IN x INSERT S /\ (lt:J->J->bool) l i} =
    x INSERT {l | l IN S /\ lt l i}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {l:J | l IN S /\ (lt:J->J->bool) l i}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S:J->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let BEAL_JETS_PRISM_CONTACTS_CHARGE = prove
 (`!(k:K ring) p av (P:beal_prism) lt (S:J->bool) sg x (j:num).
        beal_jets_prism k p av P /\ FINITE S /\
        (!i. i IN x INSERT S ==> sg i IN beal_jets_slot k) /\
        beal_jets_linear_order (x INSERT S) lt /\
        (!i. i IN S ==> lt x i)
        ==> &j pow 2 * beal_jets_prism_contacts p av P lt (x INSERT S) sg =
            &j pow 2 * beal_jets_prism_contacts p av P lt S sg +
            beal_jets_prism_charge p av P j S sg
              (ring_pow (beal_jets_prism_ring P) (beal_jets_prism_eta P (sg x)) j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_PRISM_CONTACTS_INSERT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_jets_prism_charge] THEN
  SUBGOAL_THEN
   `sum S (\i:J. beal_jets_prism_w p av (P:beal_prism) (sg i)
                   (ring_pow (beal_jets_prism_ring P)
                      (beal_jets_prism_eta P ((sg:J->num#(K->complex)) x)) j)) =
    sum S (\i. &j * beal_jets_prism_w p av P (sg i)
                      (beal_jets_prism_eta P (sg x)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_JETS_PRISM_W_POW THEN
    EXISTS_TAC `k:K ring` THEN ASM_SIMP_TAC[IN_INSERT] THEN
    MATCH_MP_TAC BEAL_JETS_PRISM_ETA THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`; `av:complex->real`] THEN
    ASM_SIMP_TAC[IN_INSERT];
    REWRITE_TAC[SUM_LMUL] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Aligned jets.                                                             *)
(* ------------------------------------------------------------------------- *)

(* Several jets aligned under a single profile *)
let beal_jets_frame_joint = new_definition
 `beal_jets_frame_joint (L:beal_series) (k:K ring) (P:beal_prism)
                        (b:beal_budget) (tt:beal_frame) (si:beal_sector)
                        (j:num) (S:J->bool) (sg:J->num#(K->complex))
                        (g:real->real) =
    beal_pc_b_probe_fsup L si
      (\i. ring_additive_group (beal_jets_frame_x tt i)) S
      (\i. beal_jets_frame_jet L k P b tt si (sg i) j g)`;;

(* The joint probe is a bounded probe *)
let BEAL_JETS_FRAME_JOINT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (j:num) (S:J->bool) sg g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        FINITE S /\ (!i. i IN S ==> sg i IN beal_jets_slot k) /\
        beal_jets_strip b g
        ==> beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_joint L k P b tt si j S sg g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  ASM_SMT_TAC[beal_jets_frame_joint; BEAL_PC_B_PROBE_FSUP; BEAL_JETS_FRAME_JET]);;

let BEAL_JETS_FRAME_JOINT_LE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (j:num) (S:J->bool) sg g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        FINITE S /\ (!i. i IN S ==> sg i IN beal_jets_slot k) /\
        beal_jets_strip b g
        ==> beal_pc_probe_le (beal_jets_frame_joint L k P b tt si j S sg g)
                             (beal_jets_frame_f tt si g)`,
  ASM_SMT_TAC[beal_jets_frame_joint; BEAL_PC_B_PROBE_FSUP_LE; BEAL_JETS_FRAME_F;
    BEAL_JETS_FRAME_JET_LE]);;

let BEAL_JETS_FRAME_STABLE_JOINT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (j:num) (S:J->bool) sg g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        FINITE S /\ (!i. i IN S ==> sg i IN beal_jets_slot k) /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_stable L si (beal_jets_frame_x tt)
              (beal_jets_frame_joint L k P b tt si j S sg g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_joint;
    BEAL_PC_B_PROBE_STABLE_FINSET_SUP; BEAL_JETS_FRAME_JET; BEAL_JETS_FRAME_STABLE_JET]);;

let BEAL_JETS_FRAME_LOSS_JET_LE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) a g D.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        j <= 2 /\
        a IN ring_carrier (beal_jets_prism_ring P) /\
        ~(beal_jets_prism_ev P s a = ring_0 (pbeal_cp av)) /\
        beal_jets_strip b g /\ beal_jets_strip_on g D
        ==> beal_jets_coeff_loss L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              a (beal_jets_frame_jet L k P b tt si s j g) <=
            beal_band_width D * (&j * (beal_jets_prism_w p av P s a))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_jets_coeff_loss; BEAL_JETS_FRAME_CAP_JET] THEN
  beal_jets_frame_inst [`s:num#(K->complex)`; `j:num`; `a:R`; `g:real->real`]
    BEAL_JETS_FRAME_LE_CAP_STAR_JET THEN
  MP_TAC(SPECL
   [`b:beal_budget`; `g:real->real`; `D:beal_band`;
    `beal_jets_prism_w p av (P:beal_prism) (s:num#(K->complex)) a`]
   BEAL_JETS_STRIP_AREA_SUB_TILT_LE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_PRISM_W_NONNEG];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `&j` o MATCH_MP(REWRITE_RULE[IMP_CONJ_ALT]
    REAL_LE_LMUL)) THEN
  REWRITE_TAC[REAL_POS] THEN REAL_ARITH_TAC);;

let BEAL_JETS_FRAME_LOSS_JOINT_LE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (j:num) (S:J->bool) sg a g D.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        FINITE S /\ (!i. i IN S ==> sg i IN beal_jets_slot k) /\
        (!i. i IN S ==> FST (sg i) <= beal_jets_budget_shifts b) /\
        j <= 2 /\
        a IN ring_carrier (beal_jets_prism_ring P) /\
        (!i. i IN S ==> ~(beal_jets_prism_ev P (sg i) a = ring_0 (pbeal_cp av))) /\
        beal_jets_strip b g /\ beal_jets_strip_on g D
        ==> beal_jets_coeff_loss L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              a (beal_jets_frame_joint L k P b tt si j S sg g) <=
            beal_band_width D * beal_jets_prism_charge p av P j S sg a`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  REWRITE_TAC[beal_jets_frame_joint; beal_jets_prism_charge; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum S (\i:J. beal_jets_coeff_loss L si (beal_jets_frame_x (tt:beal_frame))
                   (beal_jets_frame_c tt) (a:R)
                   (beal_jets_frame_jet L (k:K ring) (P:beal_prism) b tt si
                      (sg i) j g))` THEN
  BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_COEFF_LOSS_FINSET_SUP; BEAL_JETS_FRAME_JET;
    BEAL_JETS_FRAME_STABLE_JET; SUM_LE; BEAL_JETS_FRAME_LOSS_JET_LE]);;

(* a frame statement at the frame of the goal (the variables of the frame   *)
(* block), at further arguments                                              *)
let beal_jb_aligned_spec (tms:term list) (th:thm) : thm =
  ISPECL
   ([`L:beal_series`; `k:K ring`; `p:num`; `av:complex->real`;
     `P:beal_prism`; `b:beal_budget`; `tt:beal_frame`; `si:beal_sector`] @
    tms) th;;

(* Clear a scalar simultaneously modulo every branch power                   *)
let BEAL_JETS_FRAME_EXISTS_COMPLEMENT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (j:num) (S:J->bool) sg a.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        FINITE S /\ (!i. i IN S ==> sg i IN beal_jets_slot k) /\
        (!i. i IN S ==> FST (sg i) <= beal_jets_budget_shifts b) /\
        1 <= j /\ j <= 2 /\
        a IN ring_carrier (beal_jets_prism_ring P) /\
        (!i. i IN S ==> ~(beal_jets_prism_ev P (sg i) a = ring_0 (pbeal_cp av)))
        ==> ?c. c IN ring_carrier (beal_jets_prism_ring P) /\
                (!i. i IN S ==> ~(beal_jets_prism_ev P (sg i) c = ring_0 (pbeal_cp av))) /\
                beal_jets_prism_charge p av P j S sg a +
                beal_jets_prism_charge p av P j S sg c =
                &j * (&(CARD S) * beal_jets_prism_charge p av P j S sg a) /\
                (!g. beal_jets_strip b g
                     ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                           (ring_mul (beal_jets_prism_ring P) a c)
                           (beal_jets_frame_joint L k P b tt si j S sg g) =
                         beal_jets_frame_joint L k P b tt si j S sg
                           (beal_jets_strip_tilt g
                              (beal_jets_prism_charge p av P j S sg a)))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MP_TAC(ISPECL [`S:J->bool`; `sg:J->num#(K->complex)`; `j:num`;
    `a:R`] (beal_jets_frame_law BEAL_JETS_PRISM_COMMON_TEICH)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:R` (X_CHOOSE_THEN `c:R` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(z:R) IN ring_carrier (beal_jets_prism_ring (P:beal_prism))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_PRISM_IS_TEICH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:J. i IN S
          ==> ring_divides (beal_jets_prism_ring (P:beal_prism))
                (ring_pow (beal_jets_prism_ring P)
                   (beal_jets_prism_eta P ((sg:J->num#(K->complex)) i)) j)
                (ring_sub (beal_jets_prism_ring P) z
                   (ring_mul (beal_jets_prism_ring P) a c))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      RING_DIVIDES_TRANS)) THEN
    MATCH_MP_TAC RING_DIVIDES_POW_POW THEN
    MP_TAC(ISPECL
     [`beal_jets_prism_ring (P:beal_prism)`;
      `\i:J. beal_jets_prism_eta (P:beal_prism)
               ((sg:J->num#(K->complex)) i)`;
      `{i:J}`; `S:J->bool`] RING_DIVIDES_PRODUCT_SUBSET) THEN
    BEAL_JETS_FRAME_SIMP_TAC[SING_SUBSET; RING_PRODUCT_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:J. i IN S
          ==> beal_jets_prism_ev (P:beal_prism) ((sg:J->num#(K->complex)) i) z =
              beal_jets_prism_ev P (sg i)
                (ring_mul (beal_jets_prism_ring P) a c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`;
      `(sg:J->num#(K->complex)) i`;
      `ring_sub (beal_jets_prism_ring (P:beal_prism)) z
         (ring_mul (beal_jets_prism_ring P) a c)`] BEAL_JETS_PRISM_KER) THEN
    BEAL_JETS_FRAME_SIMP_TAC[RING_SUB] THEN
    SUBGOAL_THEN
     `ring_divides (beal_jets_prism_ring (P:beal_prism))
        (beal_jets_prism_eta P ((sg:J->num#(K->complex)) i))
        (ring_sub (beal_jets_prism_ring P) z
           (ring_mul (beal_jets_prism_ring P) a c))`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC RING_DIVIDES_TRANS THEN
      EXISTS_TAC
       `ring_pow (beal_jets_prism_ring (P:beal_prism))
          (beal_jets_prism_eta P ((sg:J->num#(K->complex)) i)) j` THEN
      ASM_SMT_TAC[RING_DIVIDES_POW_LE; RING_POW_1; beal_jets_frame_law BEAL_JETS_PRISM_ETA];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism (beal_jets_prism_ring (P:beal_prism),pbeal_cp av)
        (beal_jets_prism_ev P ((sg:J->num#(K->complex)) i))`
    ASSUME_TAC THENL [BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_PRISM_EV]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      BEAL_JETS_FRAME_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    MATCH_MP_TAC(MESON[RING_SUB_EQ_0]
     `!r (x:cp) y. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> ring_sub r x y = ring_0 r ==> x = y`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    BEAL_JETS_FRAME_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:J. i IN S
          ==> ~(beal_jets_prism_ev (P:beal_prism) ((sg:J->num#(K->complex)) i) c =
                ring_0 (pbeal_cp av))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`; `z:R`;
      `(sg:J->num#(K->complex)) i`] BEAL_JETS_PRISM_TEICH_NE) THEN
    SUBGOAL_THEN
     `ring_homomorphism (beal_jets_prism_ring (P:beal_prism),pbeal_cp av)
        (beal_jets_prism_ev P ((sg:J->num#(K->complex)) i))`
    ASSUME_TAC THENL [BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_PRISM_EV]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `c:R` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[beal_jets_prism_charge] THEN
    MATCH_MP_TAC(REAL_RING
     `s1 + s2 = n * (j * s1)
      ==> j * s1 + j * s2 = j * (n * (j * s1))`) THEN
    ASM_SMT_TAC[SUM_ADD; SUM_CONST; SUM_EQ; BEAL_JETS_PRISM_W_MUL; beal_jets_prism_w];
    ALL_TAC] THEN
  BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_joint; BEAL_JETS_COEFF_STAR_FINSET_SUP;
    BEAL_JETS_FRAME_JET] THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_FSUP_AGREE; BEAL_JETS_FRAME_STAR_CONGR; RING_MUL;
    BEAL_JETS_FRAME_JET_TEICH; beal_jets_prism_charge]);;

(* Suppose we know joint capacity on high profiles; then, on higher          *)
(* profiles, the scalar loss bound is attained                               *)
let BEAL_JETS_FRAME_LOSS_JOINT_OF = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (j:num) (S:J->bool) sg a g D t.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        FINITE S /\ (!i. i IN S ==> sg i IN beal_jets_slot k) /\
        (!i. i IN S ==> FST (sg i) <= beal_jets_budget_shifts b) /\
        1 <= j /\ j <= 2 /\ &0 <= t /\
        (!g. beal_jets_strip b g /\ beal_jets_strip_high g D t
             ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
                   (beal_jets_frame_joint L k P b tt si j S sg g) =
                 &j * (&(CARD S) * beal_jets_strip_area g) - beal_band_width D * t) /\
        a IN ring_carrier (beal_jets_prism_ring P) /\
        (!i. i IN S ==> ~(beal_jets_prism_ev P (sg i) a = ring_0 (pbeal_cp av))) /\
        beal_jets_strip b g /\
        beal_jets_strip_high g D (t + beal_jets_prism_charge p av P j S sg a)
        ==> beal_jets_coeff_loss L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              a (beal_jets_frame_joint L k P b tt si j S sg g) =
            beal_band_width D * beal_jets_prism_charge p av P j S sg a`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  beal_jets_frame_inst [`j:num`; `S:J->bool`; `sg:J->num#(K->complex)`;
    `a:R`] BEAL_JETS_FRAME_EXISTS_COMPLEMENT THEN
  DISCH_THEN(X_CHOOSE_THEN `c:R` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `qa = beal_jets_prism_charge p av (P:beal_prism) j (S:J->bool)
           (sg:J->num#(K->complex)) (a:R)` THEN
  SUBGOAL_THEN `&0 <= qa` ASSUME_TAC THENL
   [EXPAND_TAC "qa" THEN BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_PRISM_CHARGE_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_strip_on g D /\ beal_jets_strip_high g D t /\
    beal_jets_strip_high g D qa /\
    beal_jets_strip b (beal_jets_strip_tilt g qa) /\
    beal_jets_strip_high (beal_jets_strip_tilt g qa) D t`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[beal_jets_strip_high];
      MATCH_MP_TAC BEAL_JETS_STRIP_HIGH_MONO THEN EXISTS_TAC `t + qa` THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC BEAL_JETS_STRIP_HIGH_MONO THEN EXISTS_TAC `t + qa` THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[BEAL_JETS_STRIP_TILT];
      ASM_SIMP_TAC[BEAL_JETS_STRIP_HIGH_TILT]];
    ALL_TAC] THEN
  MP_TAC(beal_jb_aligned_spec
   [`j:num`; `S:J->bool`; `sg:J->num#(K->complex)`; `a:R`; `g:real->real`;
    `D:beal_band`] BEAL_JETS_FRAME_LOSS_JOINT_LE) THEN
  beal_jets_frame_inst [`j:num`; `S:J->bool`; `sg:J->num#(K->complex)`; `c:R`; `g:real->real`;
    `D:beal_band`] BEAL_JETS_FRAME_LOSS_JOINT_LE THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `beal_jets_frame_x (tt:beal_frame)`;
    `beal_jets_prism_ring (P:beal_prism)`;
    `beal_jets_frame_c (tt:beal_frame)`; `a:R`; `c:R`;
    `beal_jets_frame_joint L (k:K ring) (P:beal_prism) b (tt:beal_frame) si
       j (S:J->bool) sg g`] BEAL_JETS_COEFF_LOSS_MUL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_FRAME_JOINT; BEAL_JETS_FRAME_STABLE_JOINT];
    ALL_TAC] THEN
  REWRITE_TAC[beal_jets_coeff_loss] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:real->real` o check
   (free_in `beal_jets_strip_tilt` o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `g:real->real` th) THEN
    MP_TAC(SPEC `beal_jets_strip_tilt g qa` th)) THEN
  MP_TAC(SPECL [`b:beal_budget`; `g:real->real`; `D:beal_band`; `qa:real`]
    BEAL_JETS_STRIP_AREA_SUB_TILT_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`beal_pc_b_probe_cap L si
              (\i. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i))
              (beal_jets_frame_joint L (k:K ring) (P:beal_prism) b tt si j
                 (S:J->bool) sg (beal_jets_strip_tilt g qa))`,`ct:real`) THEN
  SPEC_TAC(`beal_pc_b_probe_cap L si
              (\i. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i))
              (beal_jets_frame_joint L (k:K ring) (P:beal_prism) b tt si j
                 (S:J->bool) sg g)`,`cg:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `cg - ct =
    beal_band_width D * qa +
    beal_band_width D *
    beal_jets_prism_charge p av (P:beal_prism) j (S:J->bool)
      (sg:J->num#(K->complex)) (c:R)`
  MP_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) = `:real`))) THEN
    CONV_TAC REAL_RING;
    ASM_REAL_ARITH_TAC]);;

let BEAL_JETS_FRAME_PEEL = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (j:num) (S:J->bool) sg x g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        FINITE S /\ (!i. i IN x INSERT S ==> sg i IN beal_jets_slot k) /\
        FST (sg x) <= beal_jets_budget_shifts b /\ j <= 2 /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_joint L k P b tt si j (x INSERT S) sg g) =
            beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 (ring_pow (beal_jets_prism_ring P) (beal_jets_prism_eta P (sg x)) j)
                 (beal_jets_frame_joint L k P b tt si j S sg g)) +
            &j * beal_jets_strip_area g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow (beal_jets_prism_ring (P:beal_prism))
      (beal_jets_prism_eta P ((sg:J->num#(K->complex)) x)) j IN
    ring_carrier (beal_jets_prism_ring P)`
  ASSUME_TAC THENL [BEAL_JETS_FRAME_SIMP_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_b_probe L si
      (\i. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i))
      (beal_jets_frame_joint L (k:K ring) (P:beal_prism) b tt si j
         (S:J->bool) sg g)`
  ASSUME_TAC THENL
   [BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_FRAME_JOINT; IN_INSERT]; ALL_TAC] THEN
  REWRITE_TAC[beal_jets_frame_joint; BEAL_PC_B_PROBE_FSUP_INSERT] THEN
  REWRITE_TAC[GSYM beal_jets_frame_joint] THEN
  MP_TAC(ISPECL
   [`si:beal_sector`;
    `ring_pow (beal_jets_prism_ring (P:beal_prism))
       (beal_jets_prism_eta P ((sg:J->num#(K->complex)) x)) j`;
    `beal_pc_probe_sup
      (beal_jets_frame_jet L (k:K ring) (P:beal_prism) b (tt:beal_frame) si
         ((sg:J->num#(K->complex)) x) j g)
      (beal_jets_frame_joint L k P b tt si j (S:J->bool) sg g)`]
   (beal_jets_frame_law BEAL_JETS_COEFF_CAP_ADD)) THEN
  MP_TAC(ISPECL
   [`si:beal_sector`;
    `ring_pow (beal_jets_prism_ring (P:beal_prism))
       (beal_jets_prism_eta P ((sg:J->num#(K->complex)) x)) j`;
    `beal_pc_probe_sup
      (beal_jets_frame_jet L (k:K ring) (P:beal_prism) b (tt:beal_frame) si
         ((sg:J->num#(K->complex)) x) j g)
      (beal_jets_frame_joint L k P b tt si j (S:J->bool) sg g)`;
    `beal_jets_frame_f (tt:beal_frame) si g`]
   (beal_jets_frame_law BEAL_JETS_COEFF_KER_INTERVAL)) THEN
  BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_FRAME_JET; GSYM BEAL_JETS_FRAME_JET_EQ_KER;
    BEAL_PC_PROBE_LE_SUP_LEFT; BEAL_PC_PROBE_SUP_LE; BEAL_JETS_FRAME_JET_LE;
    BEAL_JETS_FRAME_JOINT_LE; BEAL_JETS_COEFF_STAR_SUP; BEAL_JETS_FRAME_KILL_JET;
    BEAL_PC_B_PROBE_BOT_SUP; BEAL_JETS_FRAME_CAP_JET; IN_INSERT] THEN
  REAL_ARITH_TAC);;

(* a finite nonempty set with a strict linear order has a least element      *)
(* (for the induction of BEAL_JB_ALIGNED_CAP_JOINT_SIZE)                     *)
let BEAL_JB_ALIGNED_MIN = prove
 (`!(lt:J->J->bool) S.
        FINITE S /\ ~(S = {}) /\ beal_jets_linear_order S lt
        ==> ?x. x IN S /\ !i. i IN S /\ ~(i = x) ==> lt x i`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`y:J`; `S:J->bool`] THEN STRIP_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `S:J->bool = {}` THENL
   [EXISTS_TAC `y:J` THEN ASM_SIMP_TAC[IN_INSERT; NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_jets_linear_order (S:J->bool) lt` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_jets_linear_order];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:J` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [beal_jets_linear_order] o check (free_in `(y:J) INSERT S` o concl)) THEN
  SUBGOAL_THEN `(lt:J->J->bool) y m \/ lt m y` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_INSERT];
    EXISTS_TAC `y:J` THEN ASM_SMT_TAC[];
    EXISTS_TAC `m:J` THEN ASM_SMT_TAC[]]);;

(* BEAL_JETS_FRAME_CAP_JOINT, by induction on the number of slots (split     *)
(* off the least index)                                                      *)
let BEAL_JB_ALIGNED_CAP_JOINT_SIZE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (j:num) (lt:J->J->bool) sg D.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\ 1 <= j /\ j <= 2
        ==> !n (S:J->bool).
                S HAS_SIZE n /\
                (!i. i IN S ==> sg i IN beal_jets_slot k) /\
                beal_jets_linear_order S lt /\
                (!i. i IN S ==> FST (sg i) <= beal_jets_budget_shifts b) /\
                (!x y. x IN S /\ y IN S /\ sg x = sg y ==> x = y)
                ==> !g. beal_jets_strip b g /\
                        beal_jets_strip_high g D
                          (&j pow 2 * beal_jets_prism_contacts p av P lt S sg)
                        ==> beal_pc_b_probe_cap L si
                              (\i. ring_additive_group (beal_jets_frame_x tt i))
                              (beal_jets_frame_joint L k P b tt si j S sg g) =
                            &j * (&(CARD S) * beal_jets_strip_area g) -
                            beal_band_width D *
                            (&j pow 2 * beal_jets_prism_contacts p av P lt S sg)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE_0; beal_jets_frame_joint; BEAL_PC_B_PROBE_FSUP_EMPTY;
     BEAL_JETS_PRISM_CONTACTS_EMPTY; CARD_CLAUSES; BEAL_PC_B_PROBE_CAP_BOT];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  X_GEN_TAC `S:J->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE_SUC]) THEN
  SUBGOAL_THEN `FINITE (S:J->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_JB_ALIGNED_MIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:J` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?S':J->bool. S = x INSERT S' /\ ~(x IN S')`
   (X_CHOOSE_THEN `S':J->bool` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
  THENL
   [EXISTS_TAC `(S:J->bool) DELETE x` THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (S':J->bool) /\ S' HAS_SIZE n /\
    (!i. i IN S' ==> ~(i = x)) /\
    (!i. i IN S' ==> (lt:J->J->bool) x i)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `a /\ c /\ (c ==> d) /\ b ==> a /\ b /\ c /\ d`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_INSERT];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `x:J` o check (is_forall o concl) o
        check (free_in `n:num` o concl)) THEN
      REWRITE_TAC[IN_INSERT] THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_jets_linear_order (S':J->bool) lt` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_jets_linear_order];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:J->num#(K->complex)) x IN beal_jets_slot k /\
    (!i. i IN S' ==> sg i IN beal_jets_slot (k:K ring)) /\
    FST (sg x) <= beal_jets_budget_shifts b /\
    (!i. i IN S' ==> FST (sg i) <= beal_jets_budget_shifts b) /\
    (!i. i IN S' ==> ~(sg i = sg x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `S':J->bool`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[IN_INSERT];
    DISCH_THEN(LABEL_TAC "ih")] THEN
  X_GEN_TAC `g:real->real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lt:J->J->bool`; `S':J->bool`; `sg:J->num#(K->complex)`; `x:J`;
    `j:num`] (beal_jets_frame_law BEAL_JETS_PRISM_CONTACTS_CHARGE)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!i:J. i IN S'
          ==> ~(beal_jets_prism_ev (P:beal_prism) ((sg:J->num#(K->complex)) i)
                  (ring_pow (beal_jets_prism_ring P)
                     (beal_jets_prism_eta P (sg x)) j) =
                ring_0 (pbeal_cp av))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `(sg:J->num#(K->complex)) i` (beal_jets_frame_law BEAL_JETS_PRISM_EV)) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th; BEAL_JETS_PRISM_ETA]) THEN
    MP_TAC(ISPECL
     [`pbeal_cp av`;
      `beal_jets_prism_ev (P:beal_prism) ((sg:J->num#(K->complex)) i)
         (beal_jets_prism_eta P (sg x))`; `j:num`]
     INTEGRAL_DOMAIN_POW_EQ_0) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC PBEAL_M4_CP_DOMAIN THEN EXISTS_TAC `p:num` THEN
        ASM_SMT_TAC[BEAL_JETS_PRISM_PABS; BEAL_PABS];
        RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                    FORALL_IN_IMAGE]) THEN
        ASM_SIMP_TAC[BEAL_JETS_PRISM_ETA]];
      DISCH_THEN SUBST1_TAC] THEN
    BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_PRISM_EV_ETA_NE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (beal_jets_prism_ring (P:beal_prism))
      (beal_jets_prism_eta P ((sg:J->num#(K->complex)) x)) j IN
    ring_carrier (beal_jets_prism_ring P)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[BEAL_JETS_PRISM_ETA]; ALL_TAC] THEN
  ABBREV_TAC
   `e = ring_pow (beal_jets_prism_ring (P:beal_prism))
          (beal_jets_prism_eta P ((sg:J->num#(K->complex)) x)) j` THEN
  ABBREV_TAC
   `c' = &j pow 2 *
         beal_jets_prism_contacts p av (P:beal_prism) (lt:J->J->bool) S'
           (sg:J->num#(K->complex))` THEN
  ABBREV_TAC
   `q = beal_jets_prism_charge p av (P:beal_prism) j (S':J->bool)
          (sg:J->num#(K->complex)) (e:R)` THEN
  SUBGOAL_THEN `&0 <= c' /\ &0 <= q` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c'"; "q"] THEN BEAL_JETS_FRAME_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2;
     BEAL_JETS_PRISM_CONTACTS_NONNEG; BEAL_JETS_PRISM_CHARGE_NONNEG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_FRAME_PEEL; BEAL_JETS_COEFF_CAP_STAR] THEN
  MP_TAC(beal_jb_aligned_spec
   [`j:num`; `S':J->bool`; `sg:J->num#(K->complex)`; `e:R`; `g:real->real`;
    `D:beal_band`; `c':real`] BEAL_JETS_FRAME_LOSS_JOINT_OF) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `g:real->real`) THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC BEAL_JETS_STRIP_HIGH_MONO THEN
    EXISTS_TAC `c' + q` THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC);;

(* Joint capacity on a high enough profile *)
let BEAL_JETS_FRAME_CAP_JOINT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (j:num) lt (S:J->bool) sg g D.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        FINITE S /\ (!i. i IN S ==> sg i IN beal_jets_slot k) /\
        beal_jets_linear_order S lt /\
        (!i. i IN S ==> FST (sg i) <= beal_jets_budget_shifts b) /\
        (!x y. x IN S /\ y IN S /\ sg x = sg y ==> x = y) /\
        1 <= j /\ j <= 2 /\
        beal_jets_strip b g /\
        beal_jets_strip_high g D (&j pow 2 * beal_jets_prism_contacts p av P lt S sg)
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_joint L k P b tt si j S sg g) =
            &j * (&(CARD S) * beal_jets_strip_area g) -
            beal_band_width D * (&j pow 2 * beal_jets_prism_contacts p av P lt S sg)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JB_ALIGNED_CAP_JOINT_SIZE) THEN
  ASM_SMT_TAC[HAS_SIZE]);;

(* Joint capacity including scalar pull *)
let BEAL_JETS_FRAME_CAP_STAR_JOINT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (j:num) lt (S:J->bool) sg a g D.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        FINITE S /\ (!i. i IN S ==> sg i IN beal_jets_slot k) /\
        beal_jets_linear_order S lt /\
        (!i. i IN S ==> FST (sg i) <= beal_jets_budget_shifts b) /\
        (!x y. x IN S /\ y IN S /\ sg x = sg y ==> x = y) /\
        1 <= j /\ j <= 2 /\
        a IN ring_carrier (beal_jets_prism_ring P) /\
        (!i. i IN S ==> ~(beal_jets_prism_ev P (sg i) a = ring_0 (pbeal_cp av))) /\
        beal_jets_strip b g /\
        beal_jets_strip_high g D
          (&j pow 2 * beal_jets_prism_contacts p av P lt S sg +
           beal_jets_prism_charge p av P j S sg a)
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 a (beal_jets_frame_joint L k P b tt si j S sg g)) =
            &j * (&(CARD S) * beal_jets_strip_area g) -
            beal_band_width D *
            (&j pow 2 * beal_jets_prism_contacts p av P lt S sg +
             beal_jets_prism_charge p av P j S sg a)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `c' = &j pow 2 *
         beal_jets_prism_contacts p av (P:beal_prism) (lt:J->J->bool) S
           (sg:J->num#(K->complex))` THEN
  ABBREV_TAC
   `q = beal_jets_prism_charge p av (P:beal_prism) j (S:J->bool)
          (sg:J->num#(K->complex)) (a:R)` THEN
  SUBGOAL_THEN `&0 <= c' /\ &0 <= q` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c'"; "q"] THEN BEAL_JETS_FRAME_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2;
     BEAL_JETS_PRISM_CONTACTS_NONNEG; BEAL_JETS_PRISM_CHARGE_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. beal_jets_strip b g /\ beal_jets_strip_high g D c'
        ==> beal_pc_b_probe_cap L si
              (\i. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i))
              (beal_jets_frame_joint L (k:K ring) (P:beal_prism) b tt si j
                 (S:J->bool) sg g) =
            &j * (&(CARD S) * beal_jets_strip_area g) - beal_band_width D * c'`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:real->real` THEN
    beal_jets_frame_inst [`j:num`; `lt:J->J->bool`; `S:J->bool`; `sg:J->num#(K->complex)`;
      `h:real->real`; `D:beal_band`] BEAL_JETS_FRAME_CAP_JOINT;
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_JETS_COEFF_CAP_STAR] THEN
  beal_jets_frame_inst [`j:num`; `S:J->bool`; `sg:J->num#(K->complex)`; `a:R`; `g:real->real`;
    `D:beal_band`; `c':real`] BEAL_JETS_FRAME_LOSS_JOINT_OF THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:real->real`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_JETS_STRIP_HIGH_MONO THEN
    EXISTS_TAC `c' + q` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REAL_ARITH_TAC);;

type_invention_error := false;;
