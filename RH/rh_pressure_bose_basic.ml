(* ========================================================================= *)
(* Transport of tap and read derivations along ring maps of signals          *)
(* (embeddings), embeddings into extended systems, and linear operations on  *)
(* taps and reads.                                                           *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_defs.ml). Systems are named TT, UU, VV.     *)
(*  - A ring map F of signals is a function F with ring_homomorphism         *)
(*    between the signal rings rh_bose_signals; the additive map F of        *)
(*    RH_BOSE_READ_TRANSPORT is a function mapping the carrier to the        *)
(*    carrier and additive on it.                                            *)
(*  - The typing of systems is rh_bose r TT, of signals membership in        *)
(*    ring_carrier (rh_bose_signals r TT). The identity is I.                *)
(*  - The multiple of a signal x by c in the carrier of r is                 *)
(*    ring_mul (rh_bose_signals r TT) (rh_signal_c r (rh_bose_l TT) (\l. c)) *)
(*    x, and the zero pair is vec 0. Finite sums over a set of any type are  *)
(*    ring_sum over a FINITE set.                                            *)
(*  - Names: RH_BOSE_EMBEDS_ADD_ROWS and RH_BOSE_EMBEDS_ADD_TAPS say that a  *)
(*    system embeds into its extension by rows or by taps;                   *)
(*    RH_BOSE_EMBEDS_DOT_ADD_ROWS and RH_BOSE_EMBEDS_DOT_ADD_TAPS say that   *)
(*    an embedding of TT extends to the extended system.                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 41 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Functoriality.                                                            *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_READ_SIGNAL = prove
 (`!(r:A ring) TT x f.
        rh_bose r TT /\ rh_bose_read r TT x f
        ==> x IN ring_carrier (rh_bose_signals r TT)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN MATCH_MP_TAC RH_BOSE_READ_INDUCT THEN
  ASM_SIMP_TAC[RING_ADD] THEN ASM_MESON_TAC[RH_BOSE_TAPS_SIGNAL]);;

let RH_BOSE_TAPS_TRANSPORT = prove
 (`!(r:A ring) (r':B ring) TT VV F x a.
        rh_bose r TT /\
        ring_homomorphism (rh_bose_signals r TT,rh_bose_signals r' VV) F /\
        (!i. i IN rh_bose_i TT
             ==> rh_bose_taps r' VV (F (rh_bose_tap TT i)) (rh_bose_loc TT i)) /\
        (!x. x IN rh_bose_x TT
             ==> rh_bose_taps r' VV (F (rh_signal_var r (rh_bose_l TT) x))
                              (rh_bose_row TT x)) /\
        (!z s. (!l. l IN rh_bose_l TT ==> z l IN ring_carrier r) /\
               rh_view_has (rh_view_center (rh_bose_label TT)) s z
               ==> rh_bose_taps r' VV (F (rh_signal_c r (rh_bose_l TT) z))
                                (rh_pair_mk s (&0))) /\
        rh_bose_taps r TT x a
        ==> rh_bose_taps r' VV (F x) a`,
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `r':B ring`; `TT:(A)rh_bose`; `VV:(B)rh_bose`;
    `FF:(idx->(idx->num)->A)->idx->(idx->num)->B`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!x a. rh_bose_taps (r:A ring) TT x a
          ==> x IN ring_carrier (rh_bose_signals r TT) /\
              rh_bose_taps (r':B ring) VV (FF x) a`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC RH_BOSE_TAPS_INDUCT THEN
  ASM_SMT_TAC[rh_bose; RING_0; RING_ADD; RING_MUL; rh_bose_signals; RH_SIGNAL_VAR;
    RH_BOSE_SIGNAL_C_IN; RING_HOMOMORPHISM_0; RH_BOSE_TAPS_RULES; RING_HOMOMORPHISM_ADD;
    RING_HOMOMORPHISM_MUL]);;

let RH_BOSE_READ_TRANSPORT = prove
 (`!(r:A ring) (r':B ring) TT VV F x f.
        rh_bose r TT /\
        (!x. x IN ring_carrier (rh_bose_signals r TT)
             ==> F x IN ring_carrier (rh_bose_signals r' VV)) /\
        (!x y. x IN ring_carrier (rh_bose_signals r TT) /\
               y IN ring_carrier (rh_bose_signals r TT)
               ==> F (ring_add (rh_bose_signals r TT) x y) =
                   ring_add (rh_bose_signals r' VV) (F x) (F y)) /\
        (!x a. rh_bose_taps r TT x a ==> rh_bose_taps r' VV (F x) a) /\
        rh_bose_read r TT x f
        ==> rh_bose_read r' VV (F x) f`,
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `r':B ring`; `TT:(A)rh_bose`; `VV:(B)rh_bose`;
    `FF:(idx->(idx->num)->A)->idx->(idx->num)->B`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!x f. rh_bose_read (r:A ring) TT x f
          ==> x IN ring_carrier (rh_bose_signals r TT) /\
              rh_bose_read (r':B ring) VV (FF x) f`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC RH_BOSE_READ_INDUCT THEN
  ASM_SMT_TAC[RING_ADD; RH_BOSE_READ_RULES; RH_BOSE_TAPS_SIGNAL]);;

let RH_BOSE_TAPS_ROW_RULE = prove
 (`!(r:A ring) TT x. x IN rh_bose_x TT
        ==> rh_bose_taps r TT (rh_signal_var r (rh_bose_l TT) x)
                         (rh_bose_row TT x)`,
  SMT_TAC[RH_BOSE_TAPS_RULES]);;

let RH_BOSE_TAPS_HAS_RULE = prove
 (`!(r:A ring) TT (z:idx->A) s.
       (!l. l IN rh_bose_l TT ==> z l IN ring_carrier r) /\
       rh_view_has (rh_view_center (rh_bose_label TT)) s z
       ==> rh_bose_taps r TT (rh_signal_c r (rh_bose_l TT) z)
                        (rh_pair_mk s (&0))`,
  SMT_TAC[RH_BOSE_TAPS_RULES]);;

let RH_BOSE_EMBEDS_TAPS_GEN = prove
 (`!(r:A ring) TT UU e x a.
        rh_bose r TT /\ rh_bose_embeds r TT UU e /\
        rh_bose_taps r TT x a
        ==> rh_bose_taps r UU (rh_signal_rename r (rh_bose_l TT) e x) a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_embeds] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_BOSE_TAPS_TRANSPORT THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `TT:(A)rh_bose`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN REWRITE_TAC[RH_SIGNAL_RENAME_VAR] THEN
    SUBGOAL_THEN `rh_bose_row (TT:(A)rh_bose) y = rh_bose_row (UU:(A)rh_bose) (e y)`
    SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RH_BOSE_TAPS_ROW_RULE THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_SIGNAL_RENAME_C] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RH_BOSE_TAPS_HAS_RULE THEN ASM_SMT_TAC[rh_view_has; RH_VIEW_LE_DEF]]);;

let RH_BOSE_EMBEDS_TAPS = prove
 (`!(r:A ring) TT UU e x a.
        rh_bose r TT /\ rh_bose r UU /\ rh_bose_embeds r TT UU e /\
        rh_bose_taps r TT x a
        ==> rh_bose_taps r UU (rh_signal_rename r (rh_bose_l TT) e x) a`,
  MESON_TAC[RH_BOSE_EMBEDS_TAPS_GEN]);;

let RH_BOSE_TAPS_TAP_RULE = prove
 (`!(r:A ring) TT i. i IN rh_bose_i TT
        ==> rh_bose_taps r TT (rh_bose_tap TT i) (rh_bose_loc TT i)`,
  SMT_TAC[RH_BOSE_TAPS_RULES]);;

let RH_BOSE_EMBEDS_READ = prove
 (`!(r:A ring) TT UU e x f.
        rh_bose r TT /\ rh_bose r UU /\ rh_bose_embeds r TT UU e /\
        rh_bose_read r TT x f
        ==> rh_bose_read r UU (rh_signal_rename r (rh_bose_l TT) e x) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_READ_TRANSPORT THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `TT:(A)rh_bose`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_bose_signals (r:A ring) TT,rh_bose_signals r UU)
                      (rh_signal_rename r (rh_bose_l TT) e)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_embeds; rh_bose_signals; RH_SIGNAL_RENAME];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_IN_CARRIER; RH_BOSE_EMBEDS_TAPS]);;

let RH_BOSE_EMBEDS_TAPPED = prove
 (`!(r:A ring) TT UU e x f.
        rh_bose r TT /\ rh_bose r UU /\ rh_bose_embeds r TT UU e /\
        rh_bose_tapped r TT x f
        ==> rh_bose_tapped r UU (rh_signal_rename r (rh_bose_l TT) e x) f`,
  REWRITE_TAC[rh_bose_tapped] THEN MESON_TAC[RH_BOSE_EMBEDS_TAPS]);;

(* ------------------------------------------------------------------------- *)
(* Embeddings.                                                               *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_EMBEDS_ID = prove
 (`!(r:A ring) TT TT'.
        rh_bose r TT /\ rh_bose_l TT' = rh_bose_l TT /\
        rh_bose_x TT' = rh_bose_x TT /\
        rh_view_le (rh_view_center (rh_bose_label TT))
                   (rh_view_center (rh_bose_label TT')) /\
        (!x. x IN rh_bose_x TT ==> rh_bose_row TT' x = rh_bose_row TT x) /\
        (!i. i IN rh_bose_i TT
             ==> rh_bose_taps r TT' (rh_bose_tap TT i) (rh_bose_loc TT i))
        ==> rh_bose_embeds r TT TT' I`,
  ASM_SMT_TAC[rh_bose_embeds; I_THM; RH_SIGNAL_RENAME_ID; rh_bose; rh_bose_signals]);;

let RH_BOSE_EMBEDS_REFL = prove
 (`!(r:A ring) TT. rh_bose r TT ==> rh_bose_embeds r TT TT I`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_EMBEDS_ID THEN
  ASM_REWRITE_TAC[RH_VIEW_LE_REFL; RH_BOSE_TAPS_TAP_RULE] THEN
  MESON_TAC[RH_BOSE_TAPS_TAP_RULE]);;

let RH_BOSE_EMBEDS_TRANS = prove
 (`!(r:A ring) TT UU VV e d.
        rh_bose r TT /\ rh_bose r UU /\
        rh_bose_embeds r TT UU e /\ rh_bose_embeds r UU VV d
        ==> rh_bose_embeds r TT VV (d o e)`,
  ASM_SMT_TAC[rh_bose_embeds; o_THM; RH_VIEW_LE_TRANS; RH_SIGNAL_RENAME_RENAME; rh_bose;
    rh_bose_signals; RH_BOSE_EMBEDS_TAPS_GEN]);;

let RH_BOSE_EMBEDS_ADD_ROWS = prove
 (`!(r:A ring) TT Ys rw.
        rh_bose r TT ==> rh_bose_embeds r TT (rh_bose_add_rows r TT Ys rw) ixinl`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_embeds; rh_bose_add_rows; rh_bose_l; rh_bose_label;
    rh_bose_x; rh_bose_row] THEN
  REWRITE_TAC[GSYM rh_bose_l; RH_VIEW_LE_REFL; TR_BASIC_IXINL_IN_IXSUM;
              TR_BASIC_IXSUM_INJ; RESTRICTION; TR_BASIC_IXCASE] THEN
  REPEAT CONJ_TAC THENL [MESON_TAC[]; SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_add_rows (r:A ring) TT Ys rw`; `i:idx`]
                RH_BOSE_TAPS_TAP_RULE) THEN
  ASM_REWRITE_TAC[rh_bose_add_rows; rh_bose_i; rh_bose_tap; rh_bose_loc;
                  RESTRICTION]);;

let RH_BOSE_EMBEDS_DOT_ADD_ROWS = prove
 (`!(r:A ring) TT UU Zs rw e.
        rh_bose r TT /\ rh_bose_embeds r TT UU (e o ixinl) /\
        (!z. z IN Zs ==> e (ixinr z) IN rh_bose_x UU) /\
        (!u v. u IN ixsum (rh_bose_x TT) Zs /\ v IN ixsum (rh_bose_x TT) Zs /\
               e u = e v ==> u = v) /\
        (!z. z IN Zs ==> rh_bose_row UU (e (ixinr z)) = rw z)
        ==> rh_bose_embeds r (rh_bose_add_rows r TT Zs rw) UU e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_embeds; o_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_bose_add_rows; rh_bose_l; rh_bose_label; rh_bose_x;
              rh_bose_row; rh_bose_i; rh_bose_loc; rh_bose_tap] THEN
  ASM_SMT_TAC[rh_bose_l; TR_BASIC_IN_IXSUM; RESTRICTION; TR_BASIC_IXCASE;
    RH_SIGNAL_RENAME_RENAME; rh_bose; rh_bose_signals]);;

let RH_BOSE_EMBEDS_ADD_TAPS = prove
 (`!(r:A ring) TT J b z.
        rh_bose r TT /\ FINITE J /\
        (!j. j IN J ==> z j IN ring_carrier (rh_bose_signals r TT))
        ==> rh_bose_embeds r TT (rh_bose_add_taps TT J b z) I`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_EMBEDS_ID THEN
  ASM_REWRITE_TAC[rh_bose_add_taps; rh_bose_l; rh_bose_label; rh_bose_x;
                  rh_bose_row; RH_VIEW_LE_REFL] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_add_taps (TT:(A)rh_bose) J b z`;
                 `ixinl i`] RH_BOSE_TAPS_TAP_RULE) THEN
  ASM_REWRITE_TAC[rh_bose_add_taps; rh_bose_i; rh_bose_tap; rh_bose_loc; RESTRICTION;
    TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_BOSE_TAPS_ADD_TAPS = prove
 (`!(r:A ring) TT J b z j.
        j IN J ==> rh_bose_taps r (rh_bose_add_taps TT J b z) (z j) (b j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_add_taps (TT:(A)rh_bose) J b z`;
                 `ixinr j`] RH_BOSE_TAPS_TAP_RULE) THEN
  ASM_REWRITE_TAC[rh_bose_add_taps; rh_bose_i; rh_bose_tap; rh_bose_loc; RESTRICTION;
    TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_BOSE_EMBEDS_DOT_ADD_TAPS = prove
 (`!(r:A ring) TT UU J b z e.
        rh_bose_embeds r TT UU e /\
        (!j. j IN J
             ==> rh_bose_taps r UU (rh_signal_rename r (rh_bose_l TT) e (z j))
                              (b j))
        ==> rh_bose_embeds r (rh_bose_add_taps TT J b z) UU e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_embeds] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_bose_add_taps; rh_bose_l; rh_bose_label; rh_bose_x;
              rh_bose_row; rh_bose_i; rh_bose_loc; rh_bose_tap] THEN
  ASM_SMT_TAC[rh_bose_l; TR_BASIC_IN_IXSUM; RESTRICTION; TR_BASIC_IXCASE]);;

(* ------------------------------------------------------------------------- *)
(* Linear operations.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_TAPS_ZERO_RULE = prove
 (`!(r:A ring) TT a. rh_bose_taps r TT (ring_0 (rh_bose_signals r TT)) a`,
  SMT_TAC[RH_BOSE_TAPS_RULES]);;

let RH_BOSE_TAPS_ADD_RULE = prove
 (`!(r:A ring) TT x y a.
        rh_bose_taps r TT x a /\ rh_bose_taps r TT y a
        ==> rh_bose_taps r TT (ring_add (rh_bose_signals r TT) x y) a`,
  SMT_TAC[RH_BOSE_TAPS_RULES]);;

let RH_BOSE_TAPS_MUL_RULE = prove
 (`!(r:A ring) TT x y s a b.
        rh_bose_taps r TT x (rh_pair_mk s a) /\
        rh_bose_taps r TT y (rh_pair_mk s b)
        ==> rh_bose_taps r TT (ring_mul (rh_bose_signals r TT) x y)
                         (rh_pair_mk s (a + b))`,
  SMT_TAC[RH_BOSE_TAPS_RULES]);;

let RH_BOSE_TAPS_CONVEX_RULE = prove
 (`!(r:A ring) TT z a b u v.
        rh_bose_taps r TT z a /\ rh_bose_taps r TT z b /\
        &0 <= u /\ &0 <= v /\ u + v = &1
        ==> rh_bose_taps r TT z (u % a + v % b)`,
  SMT_TAC[RH_BOSE_TAPS_RULES]);;

let RH_BOSE_TAPS_LOWER_RULE = prove
 (`!(r:A ring) TT z s a b.
        rh_bose_taps r TT z (rh_pair_mk s a) /\ b <= a
        ==> rh_bose_taps r TT z (rh_pair_mk s b)`,
  SMT_TAC[RH_BOSE_TAPS_RULES]);;

let RH_BOSE_PAIR_MK_ZERO = prove
 (`rh_pair_mk (vec 0) (&0) = vec 0`,
  REWRITE_TAC[rh_pair_mk; LIFT_NUM; PASTECART_VEC]);;

let RH_BOSE_TAPS_CENTER = prove
 (`!(r:A ring) TT z.
        (!l. l IN rh_bose_l TT ==> z l IN ring_carrier r)
        ==> rh_bose_taps r TT (rh_signal_c r (rh_bose_l TT) z) (vec 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RH_BOSE_PAIR_MK_ZERO] THEN
  MATCH_MP_TAC RH_BOSE_TAPS_HAS_RULE THEN ASM_SMT_TAC[rh_view_has; RH_VIEW_REL_CENTER]);;

let RH_BOSE_TAPS_SMUL = prove
 (`!(r:A ring) TT x a c.
        rh_bose r TT /\ rh_bose_taps r TT x a /\ c IN ring_carrier r
        ==> rh_bose_taps r TT
              (ring_mul (rh_bose_signals r TT)
                        (rh_signal_c r (rh_bose_l TT) (\l. c)) x) a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a = rh_pair_mk (rh_pair_site a) (&0 + rh_pair_b a)`
  SUBST1_TAC THENL [REWRITE_TAC[REAL_ADD_LID; RH_PAIR_MK_PROJ]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_TAPS_MUL_RULE THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_TAPS_HAS_RULE THEN ASM_REWRITE_TAC[rh_view_has];
    ASM_REWRITE_TAC[RH_PAIR_MK_PROJ]]);;

let RH_BOSE_SIGNAL_NEG_LEMMA = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) x.
        x IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> ring_neg (rh_signal_ring r Ls Xs) x =
            ring_mul (rh_signal_ring r Ls Xs)
              (rh_signal_c r Ls (\l. ring_neg r (ring_1 r))) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_signal_c (r:A ring) (Ls:L->bool) (\l. ring_neg r (ring_1 r)) =
                (ring_neg (rh_signal_ring r Ls Xs) (ring_1 (rh_signal_ring r Ls Xs))
                 :L->(X->num)->A)`
  SUBST1_TAC THENL
   [MP_TAC(SPEC_ALL RH_SIGNAL_C) THEN
    DISCH_THEN(fun th ->
      MP_TAC(ISPEC `ring_1 (product_ring (Ls:L->bool) (\l. r:A ring))`
               (MATCH_MP RING_HOMOMORPHISM_NEG th)) THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[rh_signal_c; PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION];
    ASM_SIMP_TAC[RING_MUL_LNEG; RING_1; RING_MUL_LID]]);;

let RH_BOSE_TAPS_NEG = prove
 (`!(r:A ring) TT x a.
        rh_bose r TT /\ rh_bose_taps r TT x a
        ==> rh_bose_taps r TT (ring_neg (rh_bose_signals r TT) x) a`,
  ASM_SMT_TAC[RH_BOSE_TAPS_SIGNAL; rh_bose_signals; RH_BOSE_SIGNAL_NEG_LEMMA; RH_BOSE_TAPS_SMUL;
    RING_NEG; RING_1]);;

let RH_BOSE_TAPS_SUB = prove
 (`!(r:A ring) TT x y a.
        rh_bose r TT /\ rh_bose_taps r TT x a /\ rh_bose_taps r TT y a
        ==> rh_bose_taps r TT (ring_sub (rh_bose_signals r TT) x y) a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  MATCH_MP_TAC RH_BOSE_TAPS_ADD_RULE THEN ASM_SIMP_TAC[RH_BOSE_TAPS_NEG]);;

let RH_BOSE_TAPS_SUM = prove
 (`!(r:A ring) TT (s:K->bool) z a.
        rh_bose r TT /\ FINITE s /\ (!i. i IN s ==> rh_bose_taps r TT (z i) a)
        ==> rh_bose_taps r TT (ring_sum (rh_bose_signals r TT) s z) a`,
  REWRITE_TAC[IMP_CONJ] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; RH_BOSE_TAPS_ZERO_RULE; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(z:K->idx->(idx->num)->A) x IN ring_carrier (rh_bose_signals r TT)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[RH_BOSE_TAPS_SIGNAL]; ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_TAPS_ADD_RULE THEN ASM_SIMP_TAC[]);;

let RH_BOSE_SIGNAL_LIN_SUM = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (s:K->bool) c z.
        FINITE s /\ (!i. i IN s ==> c i IN ring_carrier r) /\
        (!i. i IN s ==> z i IN ring_carrier (rh_signal_ring r Ls Xs))
        ==> rh_signal_lin r Ls Xs s c z =
            ring_sum (rh_signal_ring r Ls Xs) s
              (\i. ring_mul (rh_signal_ring r Ls Xs)
                     (rh_signal_c r Ls (\l. c i)) (z i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_signal_lin] THEN
  MP_TAC(ISPECL [`Ls:L->bool`; `\l:L. poly_ring (r:A ring) (Xs:X->bool)`;
                 `s:K->bool`;
                 `\i. ring_mul (rh_signal_ring r Ls Xs)
                        (rh_signal_c (r:A ring) Ls (\l. c i))
                        ((z:K->L->(X->num)->A) i)`]
                RING_SUM_PRODUCT_RING) THEN
  REWRITE_TAC[GSYM rh_signal_ring] THEN ASM_SIMP_TAC[RING_MUL; RH_BOSE_SIGNAL_C_IN;
    RESTRICTION_EXTENSION; RH_SIGNAL_RING; RESTRICTION; rh_signal_c]);;

let RH_BOSE_TAPS_LIN = prove
 (`!(r:A ring) TT (s:K->bool) c z a.
        rh_bose r TT /\ FINITE s /\
        (!i. i IN s ==> c i IN ring_carrier r) /\
        (!i. i IN s ==> rh_bose_taps r TT (z i) a)
        ==> rh_bose_taps r TT
              (rh_signal_lin r (rh_bose_l TT) (rh_bose_x TT) s c z) a`,
  ASM_SMT_TAC[RH_BOSE_TAPS_SIGNAL; rh_bose_signals; RH_BOSE_SIGNAL_LIN_SUM; RH_BOSE_TAPS_SUM;
    RH_BOSE_TAPS_SMUL]);;

let RH_BOSE_READ_RULE_LEMMA = prove
 (`(!(r:A ring) TT z a. rh_bose_taps r TT z a
        ==> rh_bose_read r TT z (rh_pair_pl a)) /\
   (!(r:A ring) TT x y f g. rh_bose_read r TT x f /\ rh_bose_read r TT y g
        ==> rh_bose_read r TT (ring_add (rh_bose_signals r TT) x y)
                         (rh_pl_inf f g)) /\
   (!(r:A ring) TT z f g. rh_bose_read r TT z f /\ rh_bose_read r TT z g
        ==> rh_bose_read r TT z (rh_pl_sup f g)) /\
   (!(r:A ring) TT z f g. rh_bose_read r TT z f /\ rh_pl_le g f
        ==> rh_bose_read r TT z g)`,
  MESON_TAC[RH_BOSE_READ_RULES]);;

let RH_BOSE_READ_SMUL = prove
 (`!(r:A ring) TT x f c.
        rh_bose r TT /\ rh_bose_read r TT x f /\ c IN ring_carrier r
        ==> rh_bose_read r TT
              (ring_mul (rh_bose_signals r TT)
                        (rh_signal_c r (rh_bose_l TT) (\l. c)) x) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_READ_TRANSPORT THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `TT:(A)rh_bose`] THEN
  ASM_SIMP_TAC[rh_bose_signals; RH_BOSE_SIGNAL_C_IN; RING_MUL; RING_ADD_LDISTRIB;
    RH_BOSE_TAPS_SMUL]);;

let RH_BOSE_READ_NEG = prove
 (`!(r:A ring) TT x f.
        rh_bose r TT /\ rh_bose_read r TT x f
        ==> rh_bose_read r TT (ring_neg (rh_bose_signals r TT) x) f`,
  ASM_SMT_TAC[RH_BOSE_READ_TRANSPORT; RING_NEG; RING_NEG_ADD; RH_BOSE_TAPS_NEG]);;

let RH_BOSE_READ_SUB = prove
 (`!(r:A ring) TT x y f g.
        rh_bose r TT /\ rh_bose_read r TT x f /\ rh_bose_read r TT y g
        ==> rh_bose_read r TT (ring_sub (rh_bose_signals r TT) x y)
                         (rh_pl_inf f g)`,
  ASM_SMT_TAC[ring_sub; RH_BOSE_READ_RULE_LEMMA; RH_BOSE_READ_NEG]);;
