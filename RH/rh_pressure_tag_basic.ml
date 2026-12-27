(* ========================================================================= *)
(* Basic properties of tag certificates: lowering the tag and transport      *)
(* along ring maps of signals (embeddings).                                  *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_tag_defs.ml, RH/rh_pressure_bose_basic.ml;       *)
(* RH_BOSE_MV_RENAME_COEFF_1 is RH_SIGNAL_VANISHES_RENAME_LEMMA of           *)
(* RH/rh_pressure_bose_signal.ml).                                           *)
(*  - A ring map F of signals is a function with ring_homomorphism between   *)
(*    the signal rings; the map phi of the coefficients maps the carrier of  *)
(*    r into that of r'; the multiple of a signal x by a scalar c is         *)
(*    ring_mul Sig (rh_signal_c r Ls (\l. c)) x with                         *)
(*    Sig = rh_bose_signals r TT; the constant coefficient of x l is         *)
(*    x l monomial_1.                                                        *)
(*  - The systems are valid (rh_bose) where derivations are combined by      *)
(*    ring operations.                                                       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 15 theorems of this file are kept.   *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_basic.ml";;
needs "RH/rh_pressure_tag_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BOSE_TAG_LOWER = prove
 (`!(r:A ring) TT p n m x f.
        rh_bose_tag r TT p n x f /\ m <= n ==> rh_bose_tag r TT p m x f`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!n x f. rh_bose_tag (r:A ring) TT p n x f
                        ==> !m. m <= n ==> rh_bose_tag r TT p m x f`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC RH_BOSE_TAG_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `m':num` THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (ARITH_RULE `m <= 0 ==> m = 0`)) THEN
    ASM_SIMP_TAC[RH_BOSE_TAG_RULES];
    ASM_SIMP_TAC[RH_BOSE_TAG_RULES];
    ASM_SIMP_TAC[RH_BOSE_TAG_RULES];
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
      (ARITH_RULE `m <= 1 ==> m = 0 \/ m = 1`)) THEN
    ASM_SMT_TAC[RH_BOSE_TAG_RULES];
    ASM_SMT_TAC[RH_BOSE_TAG_RULES];
    ASM_SMT_TAC[RH_BOSE_TAG_RULES];
    ASM_SMT_TAC[RH_BOSE_TAG_RULES];
    ASM_MESON_TAC[RH_BOSE_TAG_RULES];
    ASM_SMT_TAC[RH_BOSE_TAG_RULES];
    SUBGOAL_THEN `?a' b'. a' <= a /\ b' <= b /\ m':num = a' + b'`
    STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `m':num <= a` THENL
       [MAP_EVERY EXISTS_TAC [`m':num`; `0`] THEN ASM_ARITH_TAC;
        MAP_EVERY EXISTS_TAC [`a:num`; `m' - a:num`] THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_BOSE_TAG_RULES]]);;

let RH_BOSE_TAG_TRANSPORT = prove
 (`!(r:A ring) (r':B ring) TT VV F phi p n x f.
        rh_bose r TT /\
        ring_homomorphism (rh_bose_signals r TT,rh_bose_signals r' VV) F /\
        (!c. c IN ring_carrier r ==> phi c IN ring_carrier r') /\
        (!x a. rh_bose_taps r TT x a ==> rh_bose_taps r' VV (F x) a) /\
        (!c x. c IN ring_carrier r /\ x IN ring_carrier (rh_bose_signals r TT)
               ==> F (ring_mul (rh_bose_signals r TT)
                               (rh_signal_c r (rh_bose_l TT) (\l. c)) x) =
                   ring_mul (rh_bose_signals r' VV)
                            (rh_signal_c r' (rh_bose_l VV) (\l. phi c)) (F x)) /\
        (!x. x IN ring_carrier (rh_bose_signals r TT) /\
             (!l. l IN rh_bose_l TT ==> x l monomial_1 = ring_0 r)
             ==> !l. l IN rh_bose_l VV ==> F x l monomial_1 = ring_0 r') /\
        rh_bose_tag r TT p n x f
        ==> rh_bose_tag r' VV p n (F x) f`,
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `r':B ring`; `TT:(A)rh_bose`; `VV:(B)rh_bose`;
    `FF:(idx->(idx->num)->A)->idx->(idx->num)->B`; `ph:A->B`; `p:num`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!n x f. rh_bose_tag (r:A ring) TT p n x f
            ==> x IN ring_carrier (rh_bose_signals r TT) /\
                rh_bose_tag (r':B ring) VV p n (FF x) f`
   (fun th -> MESON_TAC[th]) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (rh_bose_signals (r:A ring) TT)
        ==> FF x IN ring_carrier (rh_bose_signals (r':B ring) VV)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ring_divides (rh_bose_signals (r:A ring) TT)
          (ring_of_num (rh_bose_signals r TT) p) x
        ==> ring_divides (rh_bose_signals (r':B ring) VV)
              (ring_of_num (rh_bose_signals r' VV) p) (FF x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; RING_DIVIDES_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x g. rh_bose_read (r:A ring) TT x g
          ==> rh_bose_read (r':B ring) VV (FF x) g`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_READ_TRANSPORT; RING_HOMOMORPHISM_ADD];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_TAG_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_TAG_RULES];
    ASM_SMT_TAC[RH_BOSE_READ_SIGNAL; RH_BOSE_TAG_RULES];
    ASM_SMT_TAC[ring_divides; RH_BOSE_TAG_RULES];
    ASM_SMT_TAC[RH_BOSE_TAG_RULES; RH_BOSE_READ_SIGNAL; RING_HOMOMORPHISM_SUB;
      RING_HOMOMORPHISM_POW; RING_POW];
    ASM_SIMP_TAC[RING_ADD; RING_HOMOMORPHISM_ADD; RH_BOSE_TAG_RULES];
    ASM_SIMP_TAC[RH_BOSE_TAG_RULES];
    ASM_SMT_TAC[RH_BOSE_TAG_RULES];
    SUBGOAL_THEN
     `rh_signal_c (r:A ring) (rh_bose_l TT) (\l. c) IN
      ring_carrier (rh_bose_signals r TT)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[rh_bose_signals; RH_BOSE_SIGNAL_C_IN];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RH_BOSE_TAG_RULES];
    ASM_SMT_TAC[RH_BOSE_TAPS_SIGNAL; RING_MUL; RING_HOMOMORPHISM_MUL; RH_BOSE_TAG_RULES];
    ASM_SMT_TAC[RING_MUL; RING_HOMOMORPHISM_MUL; RH_BOSE_TAG_RULES]]);;

let RH_BOSE_MV_RENAME_COEFF_1 = prove
 (`!(r:A ring) (f:X->Y) p.
        p monomial_1 = ring_0 r ==> rh_mv_rename r f p monomial_1 = ring_0 r`,
  MATCH_ACCEPT_TAC RH_SIGNAL_VANISHES_RENAME_LEMMA);;

let RH_BOSE_SIGNAL_RENAME_C = prove
 (`!(r:A ring) (Ls:idx->bool) (e:idx->idx) c.
        (!l. l IN Ls ==> c l IN ring_carrier r)
        ==> rh_signal_rename r Ls e (rh_signal_c r Ls c) = rh_signal_c r Ls c`,
  ASM_SIMP_TAC[rh_signal_rename; rh_signal_c; RESTRICTION_EXTENSION; RESTRICTION;
    RH_MV_RENAME_CONST]);;

let RH_BOSE_EMBEDS_TAG = prove
 (`!(r:A ring) TT UU e p n x f.
        rh_bose r TT /\ rh_bose r UU /\ rh_bose_embeds r TT UU e /\
        rh_bose_tag r TT p n x f
        ==> rh_bose_tag r UU p n (rh_signal_rename r (rh_bose_l TT) e x) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_TAG_TRANSPORT THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `TT:(A)rh_bose`; `I:A->A`] THEN
  ASM_REWRITE_TAC[I_THM] THEN
  SUBGOAL_THEN
   `ring_homomorphism (rh_bose_signals (r:A ring) TT,rh_bose_signals r UU)
                      (rh_signal_rename r (rh_bose_l TT) e)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_embeds; rh_bose_signals; RH_SIGNAL_RENAME];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_bose_l (UU:(A)rh_bose) = rh_bose_l (TT:(A)rh_bose)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_embeds]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[RH_BOSE_EMBEDS_TAPS];
    ASM_SMT_TAC[rh_bose_signals; RH_BOSE_SIGNAL_C_IN; RING_HOMOMORPHISM_MUL;
      RH_BOSE_SIGNAL_RENAME_C];
    ASM_SIMP_TAC[RH_SIGNAL_RENAME_APPLY; RH_BOSE_MV_RENAME_COEFF_1]]);;
