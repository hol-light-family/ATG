(* ========================================================================= *)
(* The finite rings of a stage z of a scaled model, with the stage ring r,   *)
(* in which the frames of the lower jet theorem live (truncated Witt vectors *)
(* of r / p, their extension by the ring of integers, the quotient r / p^n), *)
(* the literal map from O_K / p^n, the scalar ghost map, the evaluation on   *)
(* global literals and the evaluation of frame elements at a ghost.          *)
(*                                                                           *)
(*   beal_jets_build_t k v Z n z      T: the Witt vectors of length n over   *)
(*                                    r / p                                  *)
(*   beal_jets_build_x k v Z b z      X: T tensor O_K                        *)
(*   beal_jets_build_q k v Z b z      Q: r / p^n                             *)
(*                                    (X and Q at n = beal_jets_budget_n b)  *)
(*   beal_jets_build_lit k v Z b z    lit: the literal map O_K / p^n -> X    *)
(*   beal_jets_build_late k v Z b s z late: the scalar ghost map T -> Q      *)
(*   beal_jets_build_branch k v Z b ta z                                     *)
(*                                    branch: the evaluation on global       *)
(*                                    literals, O_K -> Q                     *)
(*   beal_jets_build_listen k v Z b s ta z                                   *)
(*                                    listen: the evaluation of frame        *)
(*                                    elements at a ghost, X -> Q            *)
(*   The maps between these rings:                                           *)
(*   beal_jets_build_wmap k v Z n z   beal_witt_map (beal_jets_red_mk p r),  *)
(*                                    from the codes of the shape            *)
(*                                    Beal_shape_witt p n over r to T        *)
(*   beal_jets_build_teich k v Z n z  a |-> the Teichmuller element of the   *)
(*                                    class of a modulo p, r -> T            *)
(*   beal_jets_build_mk k v Z b z     the quotient map r -> Q                *)
(*   beal_jets_build_l k v Z b z      the structure map T -> X               *)
(*   beal_jets_build_r k v Z b z      the structure map O_K -> X             *)
(*   beal_jets_build_proj k v Z b i z the coordinate number i, X -> T        *)
(* Theorems:                                                                 *)
(*   BEAL_JETS_BUILD_T, _X, _Q                                               *)
(*                         the rings are finite; the code and the decoding   *)
(*                         are ring isomorphisms                             *)
(*   _T_CAST               p^n is zero in T                                  *)
(*   _WMAP, _TEICH, _MK, _L, _R, _PROJ, _LIT, _LATE, _BRANCH, _LISTEN        *)
(*                         the typing of the maps                            *)
(*   _WMAP_SURJ, _WMAP_MUL beal_jets_build_wmap is onto T and multiplicative *)
(*   _WMAP_EQ_ZERO, _MK_EQ_ZERO                                              *)
(*                         the kernels, in the terms of                      *)
(*                         Beal/beal_jets_late_ghost.ml                      *)
(*   _WMAP_SCALE           the image of a scaling by a is the product with   *)
(*                         the Teichmuller element of a                      *)
(*   _LIT_MOD_O            lit on the class of x is beal_jets_build_r at x   *)
(*   _LATE_TRUNC, _LATE_TEICH                                                *)
(*                         BEAL_JETS_W_LATE_TRUNC and BEAL_JETS_W_LATE_TEICH *)
(*                         at the stage rings, on codes                      *)
(*   BEAL_JETS_BUILD_BRANCH_DEF                                              *)
(*                         the definition of branch                          *)
(*   _LISTEN_L, _LISTEN_R, _LISTEN_SUM                                       *)
(*                         listen on the two structure maps; listen as a sum *)
(*                         over the indices of the basis                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z;    *)
(*   the stage index is z:beal_sm_iota; the stage ring r is the finite ring  *)
(*   on codes beal_sm_r Z z. The prime p is                                  *)
(*   tr_arith_fin_place_res_prime k v, written out (the constants take k v   *)
(*   first); a budget is b:beal_budget (Beal/beal_jet_bounds_frame.ml), its  *)
(*   n is beal_jets_budget_n b.                                              *)
(* - THE RINGS ARE ON CODES. T, X, Q are value rings of probes and the ring  *)
(*   family of a frame, so they are (idx)rings (the frame predicate asks     *)
(*   X:I->(idx)ring). The Witt vectors beal_witt p n (beal_jets_red p r) are *)
(*   a ring of sequences of cosets (Beal/beal_lib_witt.ml,                   *)
(*   Beal/beal_jets_late_ghost.ml) and beal_jets_over k a is a ring of       *)
(*   tensors (Beal/beal_jets_over.ml); they are moved to idx by beal_ix_ring *)
(*   (Beal/beal_lib_ix.ml), as beal_residue_mod_o is in                      *)
(*   Beal/beal_sector_tap_support_mod_o.ml:                                  *)
(*     T = beal_ix_ring (beal_witt p n (beal_jets_red p (beal_sm_r Z z)))    *)
(*     Q = beal_ix_ring (beal_jets_red (p EXP n) (beal_sm_r Z z))            *)
(*     X = beal_ix_ring (beal_jets_over k T)   (the tensors over the copy T) *)
(*   The code of each is beal_ix_code of the carrier and its inverse         *)
(*   beal_jets_ix_dec (Beal/beal_jets_support_ix.ml); BEAL_JETS_BUILD_T, _X, *)
(*   _Q say that they are ring isomorphisms and that the rings are finite.   *)
(*   THE ADDITIVE GROUP OF A PROBE WITH VALUES IN ONE OF THEM IS             *)
(*   ring_additive_group OF THE RING ON CODES (never a second copy).         *)
(* - Every map between these rings is a map of the rings behind the copies   *)
(*   composed or conjugated with the codes: lit (from the ring on codes      *)
(*   beal_stap_mod_ring k (p EXP n) of beal_residue_mod_o k (p EXP n)),      *)
(*   late, listen, and the six maps of the second part of the table, which   *)
(*   come from beal_witt_map (beal_jets_red_mk p r), beal_witt_teich,        *)
(*   beal_jets_red_mk (p EXP n) r, beal_jets_over_l, beal_jets_over_r,       *)
(*   beal_jets_over_proj. The domain of beal_jets_build_wmap is the set of   *)
(*   codes of the shape Beal_shape_witt p n over the stage ring              *)
(*   (beal_prof_shape_x (Beal_shape_witt p n) (beal_sm_r Z z),               *)
(*   Beal/beal_profile_shape.ml), on which the window probes live.           *)
(* - beal_jets_build_late k v Z b s z is beal_jets_w_late for the ghost      *)
(*   component m = 2 * n + s, n = beal_jets_budget_n b (the condition        *)
(*   n <= m + 1 of the late ghost map holds for every s).                    *)
(* - An element ta of the Galois group of K over the rationals is ta IN      *)
(*   group_carrier (galois_group (subfield_generated k {},k) I); the inverse *)
(*   of ta at x is inverse ta x (as in Beal/beal_jet_bounds_lower.ml). The   *)
(*   map of the global integers into the stage ring is beal_sm_glob Z z.     *)
(* - The number of the indices of the basis of O_K is beal_jets_over_ix k,   *)
(*   an index is i:num with i < beal_jets_over_ix k; the basis is            *)
(*   beal_jets_over_basis k; a sum over the indices is ring_sum over         *)
(*   {i | i < beal_jets_over_ix k}.                                          *)
(* - Typing is explicit: elements of T, X in the carriers, x in the ring of  *)
(*   integers of k, i < beal_jets_over_ix k, ta in the Galois group.         *)
(* Inputs: Beal/beal_jets_late_ghost.ml (the quotients, the late ghost map;  *)
(* through it the Witt library), Beal/beal_jets_over.ml (the tensors),       *)
(* Beal/beal_jet_bounds_lower.ml (budgets, the scaled model; through it      *)
(* Beal/beal_profile_shape.ml and Beal/beal_sector_tap_support_mod_o.ml),    *)
(* the support file Beal/beal_jets_support_ix.ml (decoding).                 *)
(* Lemmas of the proofs:                                                     *)
(*   BEAL_JETS_BUILD_SR_CODE_HOM, _POST, _PRE, _CONJ                         *)
(*                               a ring homomorphism composed with the code, *)
(*                               with the decoding, or conjugated with both  *)
(*                               is a homomorphism of the copies             *)
(*   _POST_ADD, _PRE_ADD         the same for additive maps                  *)
(*   _WFIN, _OFIN, _MFIN         the rings behind T, X and                   *)
(*                               beal_stap_mod_ring k (p EXP n) are finite   *)
(*   _WM, _WM_IN, _WMC           beal_witt_map (beal_jets_red_mk p r) on the *)
(*                               rings of the Witt library                   *)
(*   _VEC, _CODE                 codes of the shape Beal_shape_witt p n and  *)
(*                               vectors                                     *)
(*   _INV                        the inverse of an automorphism on the ring  *)
(*                               of integers                                 *)
(* and the tactic beal_jets_build_sr_tac (the opening of the proofs).        *)
(* The proofs are transports along the codes (BEAL_JETS_IX_ISO) of the       *)
(* statements of Beal/beal_jets_late_ghost.ml, Beal/beal_jets_over.ml,       *)
(* Beal/beal_lib_witt.ml and Beal/beal_profile_shape.ml.                     *)
(* Arithmetic priority: real. Every natural-number binder is annotated.      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jets_late_ghost.ml";;
needs "Beal/beal_jets_over.ml";;
needs "Beal/beal_jet_bounds_lower.ml";;
needs "Beal/beal_jets_support_ix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The three rings of a stage.                                               *)
(* ------------------------------------------------------------------------- *)

(* T: the Witt vectors of length n over r / p, on codes *)
let beal_jets_build_t = new_definition
 `beal_jets_build_t (k:K ring) (v:K->bool) (Z:beal_sm) (n:num)
                    (z:beal_sm_iota) =
    beal_ix_ring
      (beal_witt (tr_arith_fin_place_res_prime k v) n
         (beal_jets_red (tr_arith_fin_place_res_prime k v) (beal_sm_r Z z)))`;;

(* X: the tensors over T, on codes *)
let beal_jets_build_x = new_definition
 `beal_jets_build_x (k:K ring) (v:K->bool) (Z:beal_sm) (b:beal_budget)
                    (z:beal_sm_iota) =
    beal_ix_ring
      (beal_jets_over k (beal_jets_build_t k v Z (beal_jets_budget_n b) z))`;;

(* Q: the quotient r / p^n, on codes *)
let beal_jets_build_q = new_definition
 `beal_jets_build_q (k:K ring) (v:K->bool) (Z:beal_sm) (b:beal_budget)
                    (z:beal_sm_iota) =
    beal_ix_ring
      (beal_jets_red
         (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
         (beal_sm_r Z z))`;;

(* T is the copy on codes of the Witt vectors of the quotient by p; it is    *)
(* finite                                                                    *)
let BEAL_JETS_BUILD_T = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (n:num) z.
        beal_sm_scaled_model k v kappa Z
        ==> FINITE (ring_carrier (beal_jets_build_t k v Z n z)) /\
            ring_isomorphisms
              (beal_witt (tr_arith_fin_place_res_prime k v) n
                 (beal_jets_red (tr_arith_fin_place_res_prime k v)
                                (beal_sm_r Z z)),
               beal_jets_build_t k v Z n z)
              (beal_ix_code
                 (ring_carrier
                    (beal_witt (tr_arith_fin_place_res_prime k v) n
                       (beal_jets_red (tr_arith_fin_place_res_prime k v)
                                      (beal_sm_r Z z)))),
               beal_jets_ix_dec
                 (beal_witt (tr_arith_fin_place_res_prime k v) n
                    (beal_jets_red (tr_arith_fin_place_res_prime k v)
                                   (beal_sm_r Z z))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_jets_build_t] THEN
  SUBGOAL_THEN
   `FINITE (ring_carrier
      (beal_witt (tr_arith_fin_place_res_prime (k:K ring) v) n
         (beal_jets_red (tr_arith_fin_place_res_prime k v)
                        (beal_sm_r (Z:beal_sm) z))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WITT_FINITE THEN CONJ_TAC THENL
     [ASM_MESON_TAC[BEAL_SM_RES_PRIME];
      MATCH_MP_TAC BEAL_JETS_RED_FINITE THEN
      ASM_MESON_TAC[BEAL_SM_R_FINITE]];
    ASM_SIMP_TAC[BEAL_IX_RING_FINITE; BEAL_JETS_IX_ISO]]);;

(* Q is the copy on codes of the quotient by p^n; it is finite *)
let BEAL_JETS_BUILD_Q = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z.
        beal_sm_scaled_model k v kappa Z
        ==> FINITE (ring_carrier (beal_jets_build_q k v Z b z)) /\
            ring_isomorphisms
              (beal_jets_red
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
                 (beal_sm_r Z z),
               beal_jets_build_q k v Z b z)
              (beal_ix_code
                 (ring_carrier
                    (beal_jets_red
                       (tr_arith_fin_place_res_prime k v EXP
                        beal_jets_budget_n b)
                       (beal_sm_r Z z))),
               beal_jets_ix_dec
                 (beal_jets_red
                    (tr_arith_fin_place_res_prime k v EXP
                     beal_jets_budget_n b)
                    (beal_sm_r Z z)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_jets_build_q] THEN
  SUBGOAL_THEN
   `FINITE (ring_carrier
      (beal_jets_red
         (tr_arith_fin_place_res_prime (k:K ring) v EXP beal_jets_budget_n b)
         (beal_sm_r (Z:beal_sm) z)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_RED_FINITE THEN ASM_MESON_TAC[BEAL_SM_R_FINITE];
    ASM_SIMP_TAC[BEAL_IX_RING_FINITE; BEAL_JETS_IX_ISO]]);;

(* X is the copy on codes of the tensor product of T with the ring of        *)
(* integers; it is finite                                                    *)
let BEAL_JETS_BUILD_X = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z.
        beal_sm_scaled_model k v kappa Z
        ==> FINITE (ring_carrier (beal_jets_build_x k v Z b z)) /\
            ring_isomorphisms
              (beal_jets_over k
                 (beal_jets_build_t k v Z (beal_jets_budget_n b) z),
               beal_jets_build_x k v Z b z)
              (beal_ix_code
                 (ring_carrier
                    (beal_jets_over k
                       (beal_jets_build_t k v Z (beal_jets_budget_n b) z))),
               beal_jets_ix_dec
                 (beal_jets_over k
                    (beal_jets_build_t k v Z (beal_jets_budget_n b) z)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_jets_build_x] THEN
  SUBGOAL_THEN
   `FINITE (ring_carrier
      (beal_jets_over (k:K ring)
         (beal_jets_build_t k v (Z:beal_sm) (beal_jets_budget_n b) z)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_OVER_FINITE THEN
    ASM_MESON_TAC[BEAL_SM_NUMBER_FIELD; BEAL_JETS_BUILD_T];
    ASM_SIMP_TAC[BEAL_IX_RING_FINITE; BEAL_JETS_IX_ISO]]);;

let BEAL_JETS_BUILD_T_CAST = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (n:num) z.
        beal_sm_scaled_model k v kappa Z
        ==> ring_of_num (beal_jets_build_t k v Z n z)
                        (tr_arith_fin_place_res_prime k v EXP n) =
            ring_0 (beal_jets_build_t k v Z n z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `z:beal_sm_iota`] o
    MATCH_MP BEAL_JETS_BUILD_T) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[ring_isomorphisms] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `tr_arith_fin_place_res_prime (k:K ring) v EXP n`
      (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)) THEN
    MP_TAC th) THEN
  REWRITE_TAC[ring_homomorphism] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_of_num
      (beal_witt (tr_arith_fin_place_res_prime (k:K ring) v) n
         (beal_jets_red (tr_arith_fin_place_res_prime k v)
                        (beal_sm_r (Z:beal_sm) z)))
      (tr_arith_fin_place_res_prime k v EXP n) =
    ring_0
      (beal_witt (tr_arith_fin_place_res_prime k v) n
         (beal_jets_red (tr_arith_fin_place_res_prime k v) (beal_sm_r Z z)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC BEAL_WITT_CAST_P_POW THEN
    REWRITE_TAC[BEAL_JETS_RED_CAST_SELF] THEN
    ASM_MESON_TAC[BEAL_SM_RES_PRIME];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proofs (prefix BEAL_JETS_BUILD_SR): a homomorphism composed *)
(* or conjugated with the codes is a homomorphism of the copies; the         *)
(* finiteness of the rings behind the copies; the Witt vectors of the shape  *)
(* codes.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* The code is a ring homomorphism onto the copy *)
let BEAL_JETS_BUILD_SR_CODE_HOM = prove
 (`!r:A ring.
        FINITE (ring_carrier r)
        ==> ring_homomorphism (r,beal_ix_ring r)
                              (beal_ix_code (ring_carrier r))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP BEAL_JETS_IX_ISO) THEN
  SIMP_TAC[ring_isomorphisms]);;

(* A homomorphism into a finite ring, followed by the code *)
let BEAL_JETS_BUILD_SR_POST = prove
 (`!(r:A ring) (s:B ring) f.
        FINITE (ring_carrier s) /\ ring_homomorphism (r,s) f
        ==> ring_homomorphism (r,beal_ix_ring s)
              (\x. beal_ix_code (ring_carrier s) (f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `beal_ix_ring (s:B ring)`;
                 `f:A->B`; `beal_ix_code (ring_carrier (s:B ring))`]
    RING_HOMOMORPHISM_COMPOSE) THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_CODE_HOM; o_DEF]);;

(* A homomorphism from a finite ring, after the decoding *)
let BEAL_JETS_BUILD_SR_PRE = prove
 (`!(r:A ring) (s:B ring) f.
        FINITE (ring_carrier r) /\ ring_homomorphism (r,s) f
        ==> ring_homomorphism (beal_ix_ring r,s)
              (\c. f (beal_jets_ix_dec r c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_ix_ring (r:A ring)`; `r:A ring`; `s:B ring`;
                 `beal_jets_ix_dec (r:A ring)`; `f:A->B`]
    RING_HOMOMORPHISM_COMPOSE) THEN
  ASM_SIMP_TAC[BEAL_JETS_IX_DEC_HOM; o_DEF]);;

(* A homomorphism of finite rings conjugated with the codes is a             *)
(* homomorphism of the copies                                                *)
let BEAL_JETS_BUILD_SR_CONJ = prove
 (`!(r:A ring) (s:B ring) f.
        FINITE (ring_carrier r) /\ FINITE (ring_carrier s) /\
        ring_homomorphism (r,s) f
        ==> ring_homomorphism (beal_ix_ring r,beal_ix_ring s)
              (\c. beal_ix_code (ring_carrier s)
                     (f (beal_jets_ix_dec r c)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_ix_ring (r:A ring)`; `s:B ring`;
                 `\c. (f:A->B) (beal_jets_ix_dec r c)`]
    BEAL_JETS_BUILD_SR_POST) THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_PRE]);;

(* The same for additive maps *)
let BEAL_JETS_BUILD_SR_POST_ADD = prove
 (`!(G:A group) (s:B ring) f.
        FINITE (ring_carrier s) /\
        group_homomorphism (G,ring_additive_group s) f
        ==> group_homomorphism (G,ring_additive_group (beal_ix_ring s))
              (\x. beal_ix_code (ring_carrier s) (f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `ring_additive_group (s:B ring)`;
                 `ring_additive_group (beal_ix_ring (s:B ring))`;
                 `f:A->B`; `beal_ix_code (ring_carrier (s:B ring))`]
    GROUP_HOMOMORPHISM_COMPOSE) THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_CODE_HOM;
               GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; o_DEF]);;

let BEAL_JETS_BUILD_SR_PRE_ADD = prove
 (`!(r:A ring) (H:B group) f.
        FINITE (ring_carrier r) /\
        group_homomorphism (ring_additive_group r,H) f
        ==> group_homomorphism (ring_additive_group (beal_ix_ring r),H)
              (\c. f (beal_jets_ix_dec r c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_additive_group (beal_ix_ring (r:A ring))`;
                 `ring_additive_group (r:A ring)`; `H:B group`;
                 `beal_jets_ix_dec (r:A ring)`; `f:A->B`]
    GROUP_HOMOMORPHISM_COMPOSE) THEN
  ASM_SIMP_TAC[BEAL_JETS_IX_DEC_HOM;
               GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; o_DEF]);;

(* The opening of the proofs below: the definitions unfolded, the residue    *)
(* prime p and the stage ring r abbreviated, with prime p, number_field k    *)
(* and FINITE (ring_carrier r) among the assumptions                         *)
let beal_jets_build_sr_tac defs =
  REWRITE_TAC defs THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_RES_PRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:beal_sm_iota` o MATCH_MP BEAL_SM_R_FINITE) THEN
  ABBREV_TAC `p = tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ABBREV_TAC `r = beal_sm_r (Z:beal_sm) z` THEN DISCH_TAC;;

(* The Witt vectors of the quotient by p of a finite ring are finite *)
let BEAL_JETS_BUILD_SR_WFIN = prove
 (`!(p:num) (n:num) (r:A ring).
        prime p /\ FINITE (ring_carrier r)
        ==> FINITE (ring_carrier (beal_witt p n (beal_jets_red p r)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WITT_FINITE THEN
  ASM_SIMP_TAC[BEAL_JETS_RED_FINITE]);;

(* beal_witt_map (beal_jets_red_mk p r) on the rings of the Witt library *)
let BEAL_JETS_BUILD_SR_WM = prove
 (`!(p:num) (n:num) (r:A ring).
        prime p
        ==> ring_homomorphism
              (beal_witt p n r,beal_witt p n (beal_jets_red p r))
              (beal_witt_map (beal_jets_red_mk p r))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_WITT_MAP THEN
  ASM_REWRITE_TAC[BEAL_JETS_RED_MK]);;

let BEAL_JETS_BUILD_SR_WM_IN = prove
 (`!(p:num) (n:num) (r:A ring) x.
        prime p /\ x IN ring_carrier (beal_witt p n r)
        ==> beal_witt_map (beal_jets_red_mk p r) x IN
            ring_carrier (beal_witt p n (beal_jets_red p r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `r:A ring`] BEAL_JETS_BUILD_SR_WM) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* The same map followed by the code: a ring homomorphism into the copy *)
let BEAL_JETS_BUILD_SR_WMC = prove
 (`!(p:num) (n:num) (r:A ring).
        prime p /\ FINITE (ring_carrier r)
        ==> ring_homomorphism
              (beal_witt p n r,
               beal_ix_ring (beal_witt p n (beal_jets_red p r)))
              (\x. beal_ix_code
                     (ring_carrier (beal_witt p n (beal_jets_red p r)))
                     (beal_witt_map (beal_jets_red_mk p r) x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_BUILD_SR_POST THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_WFIN; BEAL_JETS_BUILD_SR_WM]);;

(* The codes of the shape Beal_shape_witt p n and the Witt vectors: the      *)
(* vector of a code, the code of a vector                                    *)
let BEAL_JETS_BUILD_SR_VEC = prove
 (`!(p:num) (n:num) (r:(idx)ring) c.
        prime p /\ c IN beal_prof_shape_x (Beal_shape_witt p n) r
        ==> beal_prof_shape_vec (Beal_shape_witt p n) r c IN
            ring_carrier (beal_witt p n r) /\
            beal_prof_shape_code (Beal_shape_witt p n)
              (beal_prof_shape_vec (Beal_shape_witt p n) r c) = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PROF_SHAPE_CODE_VEC) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP]);;

let BEAL_JETS_BUILD_SR_CODE = prove
 (`!(p:num) (n:num) (r:(idx)ring) x.
        prime p /\ x IN ring_carrier (beal_witt p n r)
        ==> beal_prof_shape_code (Beal_shape_witt p n) x IN
            beal_prof_shape_x (Beal_shape_witt p n) r /\
            beal_prof_shape_vec (Beal_shape_witt p n) r
              (beal_prof_shape_code (Beal_shape_witt p n) x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BEAL_PROF_SHAPE_VEC_CODE THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT; RING_ADDITIVE_GROUP]);;

(* The tensors over the copy T are finite (the proof of BEAL_JETS_BUILD_X)   *)
let BEAL_JETS_BUILD_SR_OFIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (n:num) z.
        beal_sm_scaled_model k v kappa Z
        ==> FINITE (ring_carrier
              (beal_jets_over k (beal_jets_build_t k v Z n z)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_OVER_FINITE THEN
  ASM_MESON_TAC[BEAL_SM_NUMBER_FIELD; BEAL_JETS_BUILD_T]);;

(* The residue ring beal_residue_mod_o k (p EXP n) is finite *)
let BEAL_JETS_BUILD_SR_MFIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (n:num).
        beal_sm_scaled_model k v kappa Z
        ==> FINITE (ring_carrier
              (beal_residue_mod_o k
                 (tr_arith_fin_place_res_prime k v EXP n)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_RESIDUE_MOD_O_FINITE THEN
  REWRITE_TAC[EXP_EQ_0] THEN
  ASM_MESON_TAC[BEAL_SM_NUMBER_FIELD; BEAL_SM_RES_PRIME; PRIME_IMP_NZ]);;

(* The inverse of an automorphism is a ring homomorphism of the integers *)
let BEAL_JETS_BUILD_SR_INV = prove
 (`!(k:K ring) ta.
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> ring_homomorphism (ring_of_integers k,ring_of_integers k)
                              (inverse ta)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN
  MP_TAC(ISPECL
   [`I:K->K`; `inverse (ta:K->K)`; `subfield_generated (k:K ring) {}`;
    `k:K ring`] GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_INVERSE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The maps between these rings.                                             *)
(* ------------------------------------------------------------------------- *)

(* beal_witt_map (beal_jets_red_mk p r) with values in T, from the codes of  *)
(* the shape Beal_shape_witt p n over the stage ring r                       *)
let beal_jets_build_wmap = new_definition
 `beal_jets_build_wmap (k:K ring) (v:K->bool) (Z:beal_sm) (n:num)
                       (z:beal_sm_iota) =
    \c. beal_ix_code
          (ring_carrier
             (beal_witt (tr_arith_fin_place_res_prime k v) n
                (beal_jets_red (tr_arith_fin_place_res_prime k v)
                               (beal_sm_r Z z))))
          (beal_witt_map
             (beal_jets_red_mk (tr_arith_fin_place_res_prime k v)
                               (beal_sm_r Z z))
             (beal_prof_shape_vec
                (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                (beal_sm_r Z z) c))`;;

(* a |-> the Teichmuller element of the class of a modulo p, in T *)
let beal_jets_build_teich = new_definition
 `beal_jets_build_teich (k:K ring) (v:K->bool) (Z:beal_sm) (n:num)
                        (z:beal_sm_iota) =
    \a. beal_ix_code
          (ring_carrier
             (beal_witt (tr_arith_fin_place_res_prime k v) n
                (beal_jets_red (tr_arith_fin_place_res_prime k v)
                               (beal_sm_r Z z))))
          (beal_witt_teich
             (beal_jets_red (tr_arith_fin_place_res_prime k v)
                            (beal_sm_r Z z)) n
             (beal_jets_red_mk (tr_arith_fin_place_res_prime k v)
                               (beal_sm_r Z z) a))`;;

(* The quotient map of the stage ring onto Q *)
let beal_jets_build_mk = new_definition
 `beal_jets_build_mk (k:K ring) (v:K->bool) (Z:beal_sm) (b:beal_budget)
                     (z:beal_sm_iota) =
    \a. beal_ix_code
          (ring_carrier
             (beal_jets_red
                (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
                (beal_sm_r Z z)))
          (beal_jets_red_mk
             (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
             (beal_sm_r Z z) a)`;;

(* The structure map T -> X *)
let beal_jets_build_l = new_definition
 `beal_jets_build_l (k:K ring) (v:K->bool) (Z:beal_sm) (b:beal_budget)
                    (z:beal_sm_iota) =
    \x. beal_ix_code
          (ring_carrier
             (beal_jets_over k
                (beal_jets_build_t k v Z (beal_jets_budget_n b) z)))
          (beal_jets_over_l k
             (beal_jets_build_t k v Z (beal_jets_budget_n b) z) x)`;;

(* The structure map O_K -> X *)
let beal_jets_build_r = new_definition
 `beal_jets_build_r (k:K ring) (v:K->bool) (Z:beal_sm) (b:beal_budget)
                    (z:beal_sm_iota) =
    \x. beal_ix_code
          (ring_carrier
             (beal_jets_over k
                (beal_jets_build_t k v Z (beal_jets_budget_n b) z)))
          (beal_jets_over_r k
             (beal_jets_build_t k v Z (beal_jets_budget_n b) z) x)`;;

(* The coordinate number i, X -> T *)
let beal_jets_build_proj = new_definition
 `beal_jets_build_proj (k:K ring) (v:K->bool) (Z:beal_sm) (b:beal_budget)
                       (i:num) (z:beal_sm_iota) =
    \c. beal_jets_over_proj k
          (beal_jets_build_t k v Z (beal_jets_budget_n b) z) i
          (beal_jets_ix_dec
             (beal_jets_over k
                (beal_jets_build_t k v Z (beal_jets_budget_n b) z)) c)`;;

(* beal_jets_build_wmap is additive from the group of the shape *)
let BEAL_JETS_BUILD_WMAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (n:num) z.
        beal_sm_scaled_model k v kappa Z
        ==> group_homomorphism
              (beal_prof_shape_xgroup
                 (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                 (beal_sm_r Z z),
               ring_additive_group (beal_jets_build_t k v Z n z))
              (beal_jets_build_wmap k v Z n z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  beal_jets_build_sr_tac[beal_jets_build_wmap; beal_jets_build_t] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_SR_POST_ADD THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_WFIN] THEN
  MP_TAC(ISPECL
   [`beal_prof_shape_xgroup (Beal_shape_witt p n) r`;
    `ring_additive_group (beal_witt p n (r:(idx)ring))`;
    `ring_additive_group (beal_witt p n (beal_jets_red p (r:(idx)ring)))`;
    `beal_prof_shape_vec (Beal_shape_witt p n) r`;
    `beal_witt_map (beal_jets_red_mk p (r:(idx)ring)):
       (num->idx)->(num->idx->bool)`]
   GROUP_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`Beal_shape_witt p n`; `r:(idx)ring`]
      BEAL_PROF_SHAPE_XGROUP) THEN
    ASM_SIMP_TAC[group_isomorphisms; BEAL_PROF_SHAPE_WITT];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_WM]]);;

(* It is onto T (BEAL_WITT_MAP_SURJECTIVE with BEAL_JETS_RED_MK_EPI) *)
let BEAL_JETS_BUILD_WMAP_SURJ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (n:num) z y.
        beal_sm_scaled_model k v kappa Z /\
        y IN ring_carrier (beal_jets_build_t k v Z n z)
        ==> ?c. c IN beal_prof_shape_x
                       (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                       (beal_sm_r Z z) /\
                beal_jets_build_wmap k v Z n z c = y`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  beal_jets_build_sr_tac[beal_jets_build_wmap; beal_jets_build_t] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`beal_witt p n (beal_jets_red p (r:(idx)ring))`; `y:idx`]
    BEAL_JETS_IX_DEC) THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_WFIN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `r:(idx)ring`;
                 `beal_jets_red p (r:(idx)ring)`;
                 `beal_jets_red_mk p (r:(idx)ring)`]
    BEAL_WITT_MAP_SURJECTIVE) THEN
  ASM_REWRITE_TAC[BEAL_JETS_RED_MK_EPI; ring_epimorphism] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC
   `beal_jets_ix_dec (beal_witt p n (beal_jets_red p (r:(idx)ring))) y`) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `beal_prof_shape_code (Beal_shape_witt p n) (x:num->idx)` THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `r:(idx)ring`; `x:num->idx`]
    BEAL_JETS_BUILD_SR_CODE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[]);;

(* It is multiplicative, with the product of Witt vectors as the bilinear    *)
(* map Beal_shape_bilin_witt_mul p n of the shape                            *)
let BEAL_JETS_BUILD_WMAP_MUL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (n:num) z c d.
        beal_sm_scaled_model k v kappa Z /\
        c IN beal_prof_shape_x
               (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
               (beal_sm_r Z z) /\
        d IN beal_prof_shape_x
               (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
               (beal_sm_r Z z)
        ==> beal_jets_build_wmap k v Z n z
              (beal_prof_shape_bilin_xf
                 (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                 (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                 (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                 (Beal_shape_bilin_witt_mul
                    (tr_arith_fin_place_res_prime k v) n)
                 (beal_sm_r Z z) c d) =
            ring_mul (beal_jets_build_t k v Z n z)
              (beal_jets_build_wmap k v Z n z c)
              (beal_jets_build_wmap k v Z n z d)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  beal_jets_build_sr_tac[beal_jets_build_wmap; beal_jets_build_t] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `r:(idx)ring`; `c:idx`]
    BEAL_JETS_BUILD_SR_VEC) THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `r:(idx)ring`; `d:idx`]
    BEAL_JETS_BUILD_SR_VEC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`Beal_shape_witt p n`; `Beal_shape_witt p n`; `Beal_shape_witt p n`;
    `Beal_shape_bilin_witt_mul p n`; `r:(idx)ring`]
   BEAL_PROF_SHAPE_BILIN_XF) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_MUL_OP] THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[beal_prof_shape_bilin_f] THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `r:(idx)ring`] BEAL_JETS_BUILD_SR_WMC) THEN
  ASM_REWRITE_TAC[ring_homomorphism] THEN ASM_SIMP_TAC[]);;

(* The kernel of beal_jets_build_wmap is the kernel of the map of the Witt   *)
(* library (the form of the hypothesis of                                    *)
(* BEAL_JETS_W_TEICH_DVD_OF_REDUCTION)                                       *)
let BEAL_JETS_BUILD_WMAP_EQ_ZERO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (n:num) z c.
        beal_sm_scaled_model k v kappa Z /\
        c IN beal_prof_shape_x
               (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
               (beal_sm_r Z z)
        ==> (beal_jets_build_wmap k v Z n z c =
             ring_0 (beal_jets_build_t k v Z n z) <=>
             beal_witt_map
               (beal_jets_red_mk (tr_arith_fin_place_res_prime k v)
                                 (beal_sm_r Z z))
               (beal_prof_shape_vec
                  (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                  (beal_sm_r Z z) c) =
             ring_0
               (beal_witt (tr_arith_fin_place_res_prime k v) n
                  (beal_jets_red (tr_arith_fin_place_res_prime k v)
                                 (beal_sm_r Z z))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  beal_jets_build_sr_tac[beal_jets_build_wmap; beal_jets_build_t] THEN
  DISCH_TAC THEN MATCH_MP_TAC BEAL_JETS_IX_CODE_EQ_ZERO THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_WFIN] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_SR_WM_IN THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_VEC]);;

(* beal_jets_build_teich k v Z n z a is an element of T *)
let BEAL_JETS_BUILD_TEICH = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (n:num) z a.
        beal_sm_scaled_model k v kappa Z /\
        a IN ring_carrier (beal_sm_r Z z)
        ==> beal_jets_build_teich k v Z n z a IN
            ring_carrier (beal_jets_build_t k v Z n z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  beal_jets_build_sr_tac[beal_jets_build_teich; beal_jets_build_t] THEN
  DISCH_TAC THEN MATCH_MP_TAC BEAL_JETS_IX_CODE_IN THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_WFIN] THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `beal_jets_red p (r:(idx)ring)`]
    BEAL_WITT_TEICH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`p:num`; `r:(idx)ring`] BEAL_JETS_RED_MK) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* The image of the product with the Teichmuller element of a; on the shape  *)
(* that product is the scaling by a                                          *)
let BEAL_JETS_BUILD_WMAP_SCALE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (n:num) z a c.
        beal_sm_scaled_model k v kappa Z /\
        a IN ring_carrier (beal_sm_r Z z) /\
        c IN beal_prof_shape_x
               (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
               (beal_sm_r Z z)
        ==> beal_jets_build_wmap k v Z n z
              (beal_prof_shape_xscale
                 (Beal_shape_witt (tr_arith_fin_place_res_prime k v) n)
                 (beal_sm_r Z z) a c) =
            ring_mul (beal_jets_build_t k v Z n z)
              (beal_jets_build_teich k v Z n z a)
              (beal_jets_build_wmap k v Z n z c)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  beal_jets_build_sr_tac
   [beal_jets_build_wmap; beal_jets_build_t; beal_jets_build_teich] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `r:(idx)ring`; `c:idx`]
    BEAL_JETS_BUILD_SR_VEC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Beal_shape_witt p n`; `r:(idx)ring`; `a:idx`]
    BEAL_PROF_SHAPE_XSCALE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_WITT_SCALE] THEN
  MP_TAC(ISPECL [`r:(idx)ring`; `beal_jets_red p (r:(idx)ring)`;
                 `beal_jets_red_mk p (r:(idx)ring)`; `n:num`; `a:idx`]
    BEAL_WITT_MAP_TEICH) THEN
  REWRITE_TAC[BEAL_JETS_RED_MK] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `r:(idx)ring`] BEAL_JETS_BUILD_SR_WMC) THEN
  ASM_REWRITE_TAC[ring_homomorphism] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `r:(idx)ring`] BEAL_WITT_TEICH) THEN
  ASM_SIMP_TAC[]);;

(* The quotient map is a ring epimorphism onto Q *)
let BEAL_JETS_BUILD_MK = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z.
        beal_sm_scaled_model k v kappa Z
        ==> ring_epimorphism (beal_sm_r Z z,beal_jets_build_q k v Z b z)
                             (beal_jets_build_mk k v Z b z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  beal_jets_build_sr_tac[beal_jets_build_mk; beal_jets_build_q] THEN
  ABBREV_TAC `m = p EXP beal_jets_budget_n b` THEN
  MP_TAC(ISPECL
   [`r:(idx)ring`; `beal_jets_red m (r:(idx)ring)`;
    `beal_ix_ring (beal_jets_red m (r:(idx)ring))`;
    `beal_jets_red_mk m (r:(idx)ring)`;
    `beal_ix_code (ring_carrier (beal_jets_red m (r:(idx)ring)))`]
   RING_EPIMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_DEF; BEAL_JETS_RED_MK_EPI] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_ISOMORPHISM_IMP_EPIMORPHISM THEN
  MATCH_MP_TAC BEAL_IX_RING THEN ASM_SIMP_TAC[BEAL_JETS_RED_FINITE]);;

(* Its kernel, in the terms of Beal/beal_jets_late_ghost.ml *)
let BEAL_JETS_BUILD_MK_EQ_ZERO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z a.
        beal_sm_scaled_model k v kappa Z /\
        a IN ring_carrier (beal_sm_r Z z)
        ==> (beal_jets_build_mk k v Z b z a =
             ring_0 (beal_jets_build_q k v Z b z) <=>
             beal_jets_red_mk
               (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
               (beal_sm_r Z z) a =
             ring_0
               (beal_jets_red
                  (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
                  (beal_sm_r Z z)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  beal_jets_build_sr_tac[beal_jets_build_mk; beal_jets_build_q] THEN
  DISCH_TAC THEN MATCH_MP_TAC BEAL_JETS_IX_CODE_EQ_ZERO THEN
  ASM_SIMP_TAC[BEAL_JETS_RED_FINITE] THEN
  MP_TAC(ISPECL [`p EXP beal_jets_budget_n b`; `r:(idx)ring`]
    BEAL_JETS_RED_MK) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* beal_jets_build_l is a ring homomorphism into X *)
let BEAL_JETS_BUILD_L = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z.
        beal_sm_scaled_model k v kappa Z
        ==> ring_homomorphism
              (beal_jets_build_t k v Z (beal_jets_budget_n b) z,
               beal_jets_build_x k v Z b z)
              (beal_jets_build_l k v Z b z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_build_l; beal_jets_build_x] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_SR_POST THEN
  REWRITE_TAC[ETA_AX; BEAL_JETS_OVER_L] THEN
  ASM_MESON_TAC[BEAL_JETS_BUILD_SR_OFIN]);;

(* beal_jets_build_r is a ring homomorphism into X *)
let BEAL_JETS_BUILD_R = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z.
        beal_sm_scaled_model k v kappa Z
        ==> ring_homomorphism
              (ring_of_integers k,beal_jets_build_x k v Z b z)
              (beal_jets_build_r k v Z b z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_build_r; beal_jets_build_x] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_SR_POST THEN
  REWRITE_TAC[ETA_AX; BEAL_JETS_OVER_R] THEN
  ASM_MESON_TAC[BEAL_JETS_BUILD_SR_OFIN]);;

(* beal_jets_build_proj is additive from X to T *)
let BEAL_JETS_BUILD_PROJ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (i:num) z.
        beal_sm_scaled_model k v kappa Z /\ i < beal_jets_over_ix k
        ==> group_homomorphism
              (ring_additive_group (beal_jets_build_x k v Z b z),
               ring_additive_group
                 (beal_jets_build_t k v Z (beal_jets_budget_n b) z))
              (beal_jets_build_proj k v Z b i z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_build_proj; beal_jets_build_x] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_SR_PRE_ADD THEN REWRITE_TAC[ETA_AX] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_BUILD_SR_OFIN];
    MATCH_MP_TAC BEAL_JETS_OVER_PROJ THEN
    ASM_MESON_TAC[BEAL_SM_NUMBER_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The literal map, the ghost map, the evaluations.                          *)
(* ------------------------------------------------------------------------- *)

(* lit: the literal map from O_K / p^n to X *)
let beal_jets_build_lit = new_definition
 `beal_jets_build_lit (k:K ring) (v:K->bool) (Z:beal_sm) (b:beal_budget)
                      (z:beal_sm_iota) =
    \y. beal_ix_code
          (ring_carrier
             (beal_jets_over k
                (beal_jets_build_t k v Z (beal_jets_budget_n b) z)))
          (beal_jets_over_literal k
             (beal_jets_build_t k v Z (beal_jets_budget_n b) z)
             (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
             (beal_jets_ix_dec
                (beal_residue_mod_o k
                   (tr_arith_fin_place_res_prime k v EXP
                    beal_jets_budget_n b)) y))`;;

(* lit is a ring homomorphism from the ring on codes of O_K / p^n *)
let BEAL_JETS_BUILD_LIT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z.
        beal_sm_scaled_model k v kappa Z
        ==> ring_homomorphism
              (beal_stap_mod_ring k
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b),
               beal_jets_build_x k v Z b z)
              (beal_jets_build_lit k v Z b z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_build_lit; beal_jets_build_x; beal_stap_mod_ring] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_SR_CONJ THEN REWRITE_TAC[ETA_AX] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_BUILD_SR_MFIN];
    ASM_MESON_TAC[BEAL_JETS_BUILD_SR_OFIN];
    MATCH_MP_TAC BEAL_JETS_OVER_LITERAL THEN
    ASM_SMT_TAC[BEAL_SM_NUMBER_FIELD; NUMBER_FIELD_IMP_FIELD;
                  BEAL_JETS_BUILD_T_CAST]]);;

let BEAL_JETS_BUILD_LIT_MOD_O = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b z x.
        beal_sm_scaled_model k v kappa Z /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_jets_build_lit k v Z b z
              (beal_stap_mod_map k
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
                 x) =
            beal_jets_build_r k v Z b z x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_build_lit; beal_jets_build_r; beal_stap_mod_map] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`beal_residue_mod_o (k:K ring)
       (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)`;
    `beal_residue_mod_o_map (k:K ring)
       (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b) x`]
   BEAL_JETS_IX_DEC_CODE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[BEAL_JETS_BUILD_SR_MFIN]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:K ring`;
      `tr_arith_fin_place_res_prime (k:K ring) v EXP beal_jets_budget_n b`]
     BEAL_RESIDUE_MOD_O_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC BEAL_JETS_OVER_LITERAL_MOD_O THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[BEAL_SM_NUMBER_FIELD; NUMBER_FIELD_IMP_FIELD;
                  BEAL_JETS_BUILD_T_CAST]]);;

(* late: the scalar ghost map T -> Q *)
let beal_jets_build_late = new_definition
 `beal_jets_build_late (k:K ring) (v:K->bool) (Z:beal_sm) (b:beal_budget)
                       (s:num) (z:beal_sm_iota) =
    \c. beal_ix_code
          (ring_carrier
             (beal_jets_red
                (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
                (beal_sm_r Z z)))
          (beal_jets_w_late (tr_arith_fin_place_res_prime k v)
             (beal_jets_budget_n b) (2 * beal_jets_budget_n b + s)
             (beal_sm_r Z z)
             (beal_jets_ix_dec
                (beal_witt (tr_arith_fin_place_res_prime k v)
                   (beal_jets_budget_n b)
                   (beal_jets_red (tr_arith_fin_place_res_prime k v)
                                  (beal_sm_r Z z))) c))`;;

(* late is a ring homomorphism *)
let BEAL_JETS_BUILD_LATE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) z.
        beal_sm_scaled_model k v kappa Z
        ==> ring_homomorphism
              (beal_jets_build_t k v Z (beal_jets_budget_n b) z,
               beal_jets_build_q k v Z b z)
              (beal_jets_build_late k v Z b s z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  beal_jets_build_sr_tac
   [beal_jets_build_late; beal_jets_build_t; beal_jets_build_q] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_SR_CONJ THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_WFIN; BEAL_JETS_RED_FINITE] THEN
  MATCH_MP_TAC BEAL_JETS_W_LATE THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* BEAL_JETS_W_LATE_TRUNC at the stage rings, on codes: the ghost map of the *)
(* reduction of a truncation is the reduction of the ghost component         *)
let BEAL_JETS_BUILD_LATE_TRUNC = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) z y.
        beal_sm_scaled_model k v kappa Z /\
        y IN beal_prof_shape_x
               (Beal_shape_witt (tr_arith_fin_place_res_prime k v)
                  (2 * beal_jets_budget_n b + s + 1))
               (beal_sm_r Z z)
        ==> beal_jets_build_late k v Z b s z
              (beal_jets_build_wmap k v Z (beal_jets_budget_n b) z
                 (beal_prof_shape_unary_xf
                    (Beal_shape_witt (tr_arith_fin_place_res_prime k v)
                       (2 * beal_jets_budget_n b + s + 1))
                    (Beal_shape_witt (tr_arith_fin_place_res_prime k v)
                       (beal_jets_budget_n b))
                    (Beal_shape_unary_trunc
                       (tr_arith_fin_place_res_prime k v)
                       (beal_jets_budget_n b)
                       (2 * beal_jets_budget_n b + s + 1))
                    (beal_sm_r Z z) y)) =
            beal_jets_build_mk k v Z b z
              (beal_prof_shape_unary_xf
                 (Beal_shape_witt (tr_arith_fin_place_res_prime k v)
                    (2 * beal_jets_budget_n b + s + 1))
                 Beal_shape_id
                 (Beal_shape_unary_ghost (tr_arith_fin_place_res_prime k v)
                    (2 * beal_jets_budget_n b + s))
                 (beal_sm_r Z z) y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  beal_jets_build_sr_tac
   [beal_jets_build_late; beal_jets_build_wmap; beal_jets_build_mk;
    beal_prof_shape_unary_xf; beal_prof_shape_unary_f;
    CONJUNCT1 beal_prof_shape_code] THEN
  ABBREV_TAC `n = beal_jets_budget_n b` THEN
  REWRITE_TAC[ADD_ASSOC] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `(2 * n + s) + 1`; `r:(idx)ring`; `y:idx`]
    BEAL_JETS_BUILD_SR_VEC) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x = beal_prof_shape_vec (Beal_shape_witt p ((2 * n + s) + 1)) r y` THEN
  STRIP_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `beal_witt_trunc (r:(idx)ring) n x IN ring_carrier (beal_witt p n r)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WITT_TRUNC_IN_CARRIER THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[BEAL_WITT_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_CODE] THEN
  MP_TAC(ISPECL
   [`beal_witt p n (beal_jets_red p (r:(idx)ring))`;
    `beal_witt_map (beal_jets_red_mk p (r:(idx)ring))
       (beal_witt_trunc r n x)`]
   BEAL_JETS_IX_DEC_CODE) THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_WFIN; BEAL_JETS_BUILD_SR_WM_IN] THEN
  DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC BEAL_JETS_W_LATE_TRUNC THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* BEAL_JETS_W_LATE_TEICH at the stage rings, on codes *)
let BEAL_JETS_BUILD_LATE_TEICH = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) z a.
        beal_sm_scaled_model k v kappa Z /\
        a IN ring_carrier (beal_sm_r Z z)
        ==> beal_jets_build_late k v Z b s z
              (beal_jets_build_teich k v Z (beal_jets_budget_n b) z a) =
            beal_jets_build_mk k v Z b z
              (ring_pow (beal_sm_r Z z) a
                 (tr_arith_fin_place_res_prime k v EXP
                  (2 * beal_jets_budget_n b + s)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  beal_jets_build_sr_tac
   [beal_jets_build_late; beal_jets_build_teich; beal_jets_build_mk] THEN
  DISCH_TAC THEN AP_TERM_TAC THEN
  ABBREV_TAC `n = beal_jets_budget_n b` THEN
  MP_TAC(ISPECL
   [`beal_witt p n (beal_jets_red p (r:(idx)ring))`;
    `beal_witt_teich (beal_jets_red p (r:(idx)ring)) n
       (beal_jets_red_mk p r (a:idx))`]
   BEAL_JETS_IX_DEC_CODE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_WFIN] THEN
    MP_TAC(ISPECL [`p:num`; `n:num`; `beal_jets_red p (r:(idx)ring)`]
      BEAL_WITT_TEICH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`p:num`; `r:(idx)ring`] BEAL_JETS_RED_MK) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC BEAL_JETS_W_LATE_TEICH THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* branch: the evaluation on global literals at a stage *)
let beal_jets_build_branch = new_definition
 `beal_jets_build_branch (k:K ring) (v:K->bool) (Z:beal_sm) (b:beal_budget)
                         (ta:K->K) (z:beal_sm_iota) =
    \x. beal_jets_build_mk k v Z b z (beal_sm_glob Z z (inverse ta x))`;;

(* branch is a ring homomorphism from the ring of integers *)
let BEAL_JETS_BUILD_BRANCH = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b ta z.
        beal_sm_scaled_model k v kappa Z /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> ring_homomorphism
              (ring_of_integers k,beal_jets_build_q k v Z b z)
              (beal_jets_build_branch k v Z b ta z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_build_branch] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:K ring)`; `ring_of_integers (k:K ring)`;
    `beal_jets_build_q (k:K ring) v (Z:beal_sm) b z`;
    `inverse (ta:K->K)`;
    `\y:K. beal_jets_build_mk (k:K ring) v (Z:beal_sm) b z
             (beal_sm_glob Z z y)`]
   RING_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_BUILD_SR_INV] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:K ring)`; `beal_sm_r (Z:beal_sm) z`;
    `beal_jets_build_q (k:K ring) v (Z:beal_sm) b z`;
    `beal_sm_glob (Z:beal_sm) z`;
    `beal_jets_build_mk (k:K ring) v (Z:beal_sm) b z`]
   RING_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[BEAL_SM_GLOB; BEAL_JETS_BUILD_MK; ring_epimorphism]);;

(* The definition of branch, for every x *)
let BEAL_JETS_BUILD_BRANCH_DEF = prove
 (`!(k:K ring) v (Z:beal_sm) b ta z x.
        beal_jets_build_branch k v Z b ta z x =
        beal_jets_build_mk k v Z b z (beal_sm_glob Z z (inverse ta x))`,
  REWRITE_TAC[beal_jets_build_branch]);;

(* listen: the evaluation of frame elements at a ghost *)
let beal_jets_build_listen = new_definition
 `beal_jets_build_listen (k:K ring) (v:K->bool) (Z:beal_sm) (b:beal_budget)
                         (s:num) (ta:K->K) (z:beal_sm_iota) =
    \c. beal_jets_over_lift k
          (beal_jets_build_t k v Z (beal_jets_budget_n b) z)
          (beal_jets_build_q k v Z b z)
          (beal_jets_build_late k v Z b s z)
          (beal_jets_build_branch k v Z b ta z)
          (beal_jets_ix_dec
             (beal_jets_over k
                (beal_jets_build_t k v Z (beal_jets_budget_n b) z)) c)`;;

(* listen is a ring homomorphism *)
let BEAL_JETS_BUILD_LISTEN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) ta z.
        beal_sm_scaled_model k v kappa Z /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> ring_homomorphism
              (beal_jets_build_x k v Z b z,beal_jets_build_q k v Z b z)
              (beal_jets_build_listen k v Z b s ta z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_build_listen; beal_jets_build_x] THEN
  MATCH_MP_TAC BEAL_JETS_BUILD_SR_PRE THEN REWRITE_TAC[ETA_AX] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_BUILD_SR_OFIN];
    MATCH_MP_TAC BEAL_JETS_OVER_LIFT THEN
    ASM_SMT_TAC[BEAL_JETS_BUILD_LATE; BEAL_JETS_BUILD_BRANCH]]);;

let BEAL_JETS_BUILD_LISTEN_L = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) ta z x.
        beal_sm_scaled_model k v kappa Z /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        x IN ring_carrier (beal_jets_build_t k v Z (beal_jets_budget_n b) z)
        ==> beal_jets_build_listen k v Z b s ta z
              (beal_jets_build_l k v Z b z x) =
            beal_jets_build_late k v Z b s z x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_build_listen; beal_jets_build_l] THEN
  MP_TAC(ISPECL
   [`beal_jets_over (k:K ring)
       (beal_jets_build_t k v (Z:beal_sm) (beal_jets_budget_n b) z)`;
    `beal_jets_over_l (k:K ring)
       (beal_jets_build_t k v (Z:beal_sm) (beal_jets_budget_n b) z) x`]
   BEAL_JETS_IX_DEC_CODE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_BUILD_SR_OFIN; BEAL_JETS_OVER_L_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_OVER_LIFT_L THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_LATE; BEAL_JETS_BUILD_BRANCH]);;

let BEAL_JETS_BUILD_LISTEN_R = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) ta z x.
        beal_sm_scaled_model k v kappa Z /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_jets_build_listen k v Z b s ta z
              (beal_jets_build_r k v Z b z x) =
            beal_jets_build_branch k v Z b ta z x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_build_listen; beal_jets_build_r] THEN
  MP_TAC(ISPECL
   [`beal_jets_over (k:K ring)
       (beal_jets_build_t k v (Z:beal_sm) (beal_jets_budget_n b) z)`;
    `beal_jets_over_r (k:K ring)
       (beal_jets_build_t k v (Z:beal_sm) (beal_jets_budget_n b) z) x`]
   BEAL_JETS_IX_DEC_CODE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_BUILD_SR_OFIN; BEAL_JETS_OVER_R_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_JETS_OVER_LIFT_R THEN
  ASM_SMT_TAC[BEAL_JETS_BUILD_LATE; BEAL_JETS_BUILD_BRANCH]);;

let BEAL_JETS_BUILD_LISTEN_SUM = prove
 (`!(k:K ring) v kappa (Z:beal_sm) b (s:num) ta z x.
        beal_sm_scaled_model k v kappa Z /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        x IN ring_carrier (beal_jets_build_x k v Z b z)
        ==> beal_jets_build_listen k v Z b s ta z x =
            ring_sum (beal_jets_build_q k v Z b z)
              {i | i < beal_jets_over_ix k}
              (\i. ring_mul (beal_jets_build_q k v Z b z)
                     (beal_jets_build_late k v Z b s z
                        (beal_jets_build_proj k v Z b i z x))
                     (beal_jets_build_branch k v Z b ta z
                        (beal_jets_over_basis k i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_NUMBER_FIELD) THEN
  REWRITE_TAC[beal_jets_build_listen; beal_jets_build_proj] THEN
  ABBREV_TAC
   `tt = beal_jets_build_t (k:K ring) v (Z:beal_sm)
           (beal_jets_budget_n b) z` THEN
  ABBREV_TAC `q = beal_jets_build_q (k:K ring) v (Z:beal_sm) b z` THEN
  ABBREV_TAC `late = beal_jets_build_late (k:K ring) v (Z:beal_sm) b s z` THEN
  ABBREV_TAC
   `branch = beal_jets_build_branch (k:K ring) v (Z:beal_sm) b ta z` THEN
  SUBGOAL_THEN
   `ring_homomorphism (tt,q) (late:idx->idx) /\
    ring_homomorphism (ring_of_integers (k:K ring),q) (branch:K->idx) /\
    FINITE (ring_carrier (beal_jets_over (k:K ring) (tt:(idx)ring)))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tt"; "q"; "late"; "branch"] THEN
    ASM_SMT_TAC[BEAL_JETS_BUILD_LATE; BEAL_JETS_BUILD_BRANCH;
                  BEAL_JETS_BUILD_SR_OFIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`beal_jets_over (k:K ring) (tt:(idx)ring)`; `x:idx`]
    BEAL_JETS_IX_DEC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `x IN ring_carrier (beal_jets_build_x (k:K ring) v (Z:beal_sm) b z)` THEN
    ASM_REWRITE_TAC[beal_jets_build_x];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = beal_jets_ix_dec (beal_jets_over (k:K ring) (tt:(idx)ring)) x` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `tt:(idx)ring`; `y:(idx#K->int)->bool`]
    BEAL_JETS_OVER_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `tt:(idx)ring`; `q:(idx)ring`; `late:idx->idx`;
    `branch:K->idx`] BEAL_JETS_OVER_LIFT_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i. i < beal_jets_over_ix (k:K ring)
         ==> beal_jets_over_basis k i IN ring_carrier (ring_of_integers k)) /\
    (!i. i < beal_jets_over_ix (k:K ring)
         ==> beal_jets_over_proj k (tt:(idx)ring) i y IN ring_carrier tt)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_OVER_PROJ_IN; BEAL_JETS_OVER_BASIS_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_jets_over (k:K ring) (tt:(idx)ring)`; `q:(idx)ring`;
    `beal_jets_over_lift (k:K ring) (tt:(idx)ring) (q:(idx)ring)
       late branch`]
   (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\i. ring_mul (beal_jets_over (k:K ring) (tt:(idx)ring))
             (beal_jets_over_l k tt (beal_jets_over_proj k tt i y))
             (beal_jets_over_r k tt (beal_jets_over_basis k i))`;
    `{i:num | i < beal_jets_over_ix (k:K ring)}`]) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[BEAL_JETS_OVER_L_IN_CARRIER; BEAL_JETS_OVER_R_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

type_invention_error := false;;
