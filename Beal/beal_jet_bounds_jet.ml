(* ========================================================================= *)
(* THE JETS OF A FRAME. The block of a shift m to depth j is the main probe  *)
(* pulled by xi m ^ (beal_jets_budget_n b - j); the jet of a slot s to       *)
(* depth j (one or two) is its block pulled by coeta s ^ j. Blocks and jets  *)
(* are stable, monotone, compatible with sup, cooling and Teichmuller        *)
(* multipliers; for shifts within the budget and depth at most two they are  *)
(* kernels of powers of xi and of the branch parameter eta s, of capacity j  *)
(* times the degree times the area (blocks) and j times the area (jets);     *)
(* the jet of depth one is the ghost; the first layer of a scalar pull sees  *)
(* the valuation of the coefficient.                                         *)
(*                                                                           *)
(* The constants.                                                            *)
(*   beal_jets_frame_block L P b tt si m j g   the block of the shift m to   *)
(*                               depth j (BEAL_JETS_FRAME_BLOCK: a bounded   *)
(*                               probe)                                      *)
(*   beal_jets_frame_jet L k P b tt si s j g   the jet of the slot s to      *)
(*                               depth j (BEAL_JETS_FRAME_JET: a bounded     *)
(*                               probe)                                      *)
(* The theorems on blocks: BEAL_JETS_FRAME_STABLE_BLOCK, _BLOCK_LE,          *)
(* _BLOCK_BOT, _BLOCK_MONO, _BLOCK_ONE_LE_TWO, _CANCEL_BLOCK, _BLOCK_TEICH,  *)
(* _BLOCK_EQ_KER, _KILL_BLOCK, _CAP_BLOCK, _LIT_BLOCK.                       *)
(* The theorems on jets: BEAL_JETS_FRAME_STABLE_JET, _JET_LE_BLOCK, _JET_LE, *)
(* _JET_BOT, _JET_MONO, _CEIL_JET, _JET_COOL, _CANCEL, _ONE_LE_TWO,          *)
(* _JET_TEICH, _JET_EQ_KER, _KILL_JET, _STAR_CONGR, _ONE_EQ_KER,             *)
(* _ONE_EQ_GHOST, _KILL_ONE, _CAP_ONE, _CAP_MIXED, _CAP_TWO, _JET_ZERO,      *)
(* _CAP_JET, _ONE_SCALAR, _CAP_STAR_TWO, _LE_CAP_STAR_JET, _JET_UNIT.        *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_curved.ml,                                 *)
(* Beal/beal_jet_bounds_full_rank.ml).                                       *)
(* - THE ARGUMENTS OF beal_jets_frame_block AND beal_jets_frame_jet: the     *)
(*   series L, then the parameters of the frame that the definition needs    *)
(*   (block: the prism P and the budget b; jet: also the field k, for        *)
(*   beal_jets_prism_coeta), the frame tt, then the sector si and m j g      *)
(*   resp. s j g. The values are bounded probes on                           *)
(*   \i. ring_additive_group (beal_jets_frame_x tt i). The natural-number    *)
(*   subtraction beal_jets_budget_n b - j is truncated.                      *)
(* - A slot is s IN beal_jets_slot k, with the shift FST s; xi m, eta s,     *)
(*   coeta s and the maps w, ev of the prism are beal_jets_prism_xi P m,     *)
(*   beal_jets_prism_eta P s, beal_jets_prism_coeta k P s,                   *)
(*   beal_jets_prism_w p av P s z, beal_jets_prism_ev P s a; powers in the   *)
(*   ring of the prism are ring_pow.                                         *)
(* - Every statement has the frame block of hypotheses (header of            *)
(*   Beal/beal_jet_bounds_curved.ml); a slot variable has                    *)
(*   s IN beal_jets_slot k; an element a, c, z of the ring of the prism is   *)
(*   in the carrier (a Teichmuller element by beal_jets_prism_is_teich).     *)
(* - Monotone is written out (BEAL_JETS_FRAME_BLOCK_MONO, _JET_MONO).        *)
(* - BEAL_JETS_FRAME_JET_UNIT: the norm of beal_jets_prism_ev P s a is       *)
(*   pbeal_cnorm av of it.                                                   *)
(* Inputs: Beal/beal_jet_bounds_full_rank.ml (through it beal_jets_curved,   *)
(* the strips, the coefficient calculus, frames, the prism).                 *)
(* OCaml helpers: BEAL_JETS_FRAME_SIDE_TAC, beal_jets_frame_inst,            *)
(* beal_jets_frame_coeff. Auxiliary lemma: BEAL_JB_JET_RING_SQ (a ring       *)
(* identity).                                                                *)
(* Arithmetic priority: real. The natural-number binders m, j are            *)
(* annotated; p is fixed by the predicates.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 41 of the 45 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_full_rank.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Blocks.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The tactic that closes the standard side conditions of the proofs about   *)
(* blocks and jets (elements of the ring of the prism, the typing of the     *)
(* main probes)                                                              *)
let BEAL_JETS_FRAME_SIDE_TAC : tactic =
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JETS_FRAME_F) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC RING_POW THEN
    ASM_MESON_TAC[BEAL_JETS_PRISM_XI; BEAL_JETS_PRISM_ETA;
                  BEAL_JETS_PRISM_COETA];
    W(fun (asl,w) ->
        if is_binary "IN" w then
          ASM_MESON_TAC[BEAL_JETS_PRISM_XI; BEAL_JETS_PRISM_ETA;
                        BEAL_JETS_PRISM_COETA; BEAL_JETS_PRISM_IS_TEICH]
        else NO_TAC)];;

(* A statement about the frame of the goal at the given further arguments,   *)
(* with its hypotheses rewritten by the assumptions                          *)
let beal_jets_frame_inst (tms:term list) (th:thm) : tactic =
  MP_TAC(ISPECL
   ([`L:beal_series`; `k:K ring`; `p:num`; `av:complex->real`;
     `P:beal_prism`; `b:beal_budget`; `tt:beal_frame`; `si:beal_sector`] @
    tms) th) THEN
  ASM_REWRITE_TAC[ARITH];;

(* Apply a law of the coefficient calculus at the frame *)
let beal_jets_frame_coeff (th:thm) : tactic =
  MATCH_MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `beal_jets_frame_x (tt:beal_frame)`;
    `beal_jets_prism_ring (P:beal_prism)`] th) THEN
  ASM_REWRITE_TAC[];;

(* The block: frame probe for a whole shifted xi to depth j *)
let beal_jets_frame_block = new_definition
 `beal_jets_frame_block (L:beal_series) (P:beal_prism) (b:beal_budget)
                        (tt:beal_frame) (si:beal_sector) (m:num) (j:num)
                        (g:real->real) =
    beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
      (ring_pow (beal_jets_prism_ring P) (beal_jets_prism_xi P m)
                (beal_jets_budget_n b - j))
      (beal_jets_frame_f tt si g)`;;

(* A block is a bounded probe *)
let BEAL_JETS_FRAME_BLOCK = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g
        ==> beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_block L P b tt si m j g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_block]);;

let BEAL_JETS_FRAME_STABLE_BLOCK = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_stable L si (beal_jets_frame_x tt)
              (beal_jets_frame_block L P b tt si m j g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_block;
    BEAL_JETS_COEFF_STABLE_STAR; BEAL_JETS_FRAME_STABLE_F]);;

let BEAL_JETS_FRAME_BLOCK_LE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g
        ==> beal_pc_probe_le (beal_jets_frame_block L P b tt si m j g)
                             (beal_jets_frame_f tt si g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_block; BEAL_JETS_COEFF_STAR_LE;
    BEAL_JETS_FRAME_STABLE_F]);;

let BEAL_JETS_FRAME_BLOCK_BOT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num).
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt
        ==> beal_jets_frame_block L P b tt si m j beal_jets_strip_bot =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_block; BEAL_JETS_FRAME_F_BOT;
    BEAL_JETS_COEFF_STAR_BOT]);;

(* Blocks are monotone in the strip *)
let BEAL_JETS_FRAME_BLOCK_MONO = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) f g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip_le f g
        ==> beal_pc_probe_le (beal_jets_frame_block L P b tt si m j f)
                             (beal_jets_frame_block L P b tt si m j g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_block;
    BEAL_JETS_COEFF_STAR_MONO; BEAL_JETS_FRAME_F_MONO]);;

let BEAL_JETS_FRAME_BLOCK_ONE_LE_TWO = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g
        ==> beal_pc_probe_le (beal_jets_frame_block L P b tt si m 1 g)
                             (beal_jets_frame_block L P b tt si m 2 g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  REWRITE_TAC[beal_jets_frame_block] THEN
  beal_jets_frame_coeff BEAL_JETS_COEFF_STAR_ANTI THEN
  REPEAT CONJ_TAC THEN TRY BEAL_JETS_FRAME_SIDE_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_STABLE_F];
    MATCH_MP_TAC RING_DIVIDES_POW_LE THEN
    CONJ_TAC THENL [BEAL_JETS_FRAME_SIDE_TAC; ARITH_TAC]]);;

let BEAL_JETS_FRAME_CANCEL_BLOCK = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_xi P m) (beal_jets_frame_block L P b tt si m 2 g) =
            beal_jets_frame_block L P b tt si m 1 g`,
  REPEAT STRIP_TAC THEN
  BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_block; GSYM BEAL_JETS_COEFF_STAR_MUL] THEN
  ASM_SMT_TAC[BEAL_JETS_BUDGET_BIG; RING_POW_ADD; RING_POW_1; BEAL_JETS_PRISM_XI]);;

let BEAL_JETS_FRAME_BLOCK_TEICH = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) s z g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ beal_jets_prism_is_teich P z /\
        ~(z = ring_0 (beal_jets_prism_ring P)) /\
        beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              z (beal_jets_frame_block L P b tt si m j g) =
            beal_jets_frame_block L P b tt si m j
              (beal_jets_strip_tilt g (beal_jets_prism_w p av P s z))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  ASM_SMT_TAC[beal_jets_frame_block; BEAL_JETS_COEFF_STAR_SWAP; BEAL_JETS_FRAME_STAR_F; RING_POW;
    BEAL_JETS_PRISM_XI; BEAL_JETS_PRISM_IS_TEICH; BEAL_JETS_FRAME_F]);;

let BEAL_JETS_FRAME_BLOCK_EQ_KER = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        m <= beal_jets_budget_shifts b /\ j <= 2 /\ beal_jets_strip b g
        ==> beal_jets_frame_block L P b tt si m j g =
            beal_jets_coeff_ker L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (ring_pow (beal_jets_prism_ring P) (beal_jets_prism_xi P m) j)
              (beal_jets_frame_f tt si g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  REWRITE_TAC[beal_jets_frame_block] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_FULL_KER_POW THEN
  REPEAT CONJ_TAC THEN
  TRY BEAL_JETS_FRAME_SIDE_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_FULL];
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_BUDGET_BIG) THEN
    ASM_ARITH_TAC]);;

let BEAL_JETS_FRAME_KILL_BLOCK = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        m <= beal_jets_budget_shifts b /\ j <= 2 /\ beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (ring_pow (beal_jets_prism_ring P) (beal_jets_prism_xi P m) j)
              (beal_jets_frame_block L P b tt si m j g) =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_FRAME_BLOCK_EQ_KER;
    BEAL_JETS_COEFF_KILL_KER]);;

let BEAL_JETS_FRAME_CAP_BLOCK = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        m <= beal_jets_budget_shifts b /\ j <= 2 /\ beal_jets_strip b g
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_block L P b tt si m j g) =
            &j * (&(extension_degree (subfield_generated k {},k) I) *
                  beal_jets_strip_area g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_FRAME_BLOCK_EQ_KER; BEAL_JETS_COEFF_CAP_KER] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `beal_jets_prism_ring (P:beal_prism)`;
    `beal_jets_frame_x (tt:beal_frame)`; `beal_jets_frame_c (tt:beal_frame)`;
    `beal_jets_prism_xi (P:beal_prism) m`; `beal_jets_budget_n b`;
    `beal_jets_frame_f (tt:beal_frame) si g`; `j:num`]
   BEAL_JETS_COEFF_FULL_LOSS_POW_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY BEAL_JETS_FRAME_SIDE_TAC THENL
     [ASM_SIMP_TAC[BEAL_JETS_FRAME_FULL];
      FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_BUDGET_BIG) THEN
      ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_LOSS_XI]);;

(* A block pulled by the literal map is a pulled tap (on the ring mod p^j) *)
let BEAL_JETS_FRAME_LIT_BLOCK = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) g D t.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g /\ beal_jets_period p D /\
        beal_jets_strip_flat g D t /\
        beal_jets_strip_low g (beal_jets_threshold p m) /\
        j <= beal_jets_budget_n b
        ==> beal_pc_b_probe_pull L si
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_block L P b tt si m j g)
              (beal_jets_frame_literal tt) =
            beal_pc_b_probe_pull L si
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP beal_jets_budget_n b)))
              (\i. ring_additive_group (beal_stap_mod_ring k (p EXP j)))
              (beal_pc_b_probe_tap L si (ring_additive_group (beal_stap_mod_ring k (p EXP j))) t)
              (beal_jets_down k (p EXP j) (p EXP beal_jets_budget_n b))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_frame_block] THEN
  MATCH_MP_TAC BEAL_JETS_FRAME_LIT_XI_POW THEN MAP_EVERY EXISTS_TAC [`av:complex->real`;
    `D:beal_band`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Jets.                                                                     *)
(* ------------------------------------------------------------------------- *)

(* The jet: probe for a branch parameter to depth j (one or two) *)
let beal_jets_frame_jet = new_definition
 `beal_jets_frame_jet (L:beal_series) (k:K ring) (P:beal_prism)
                      (b:beal_budget) (tt:beal_frame) (si:beal_sector)
                      (s:num#(K->complex)) (j:num) (g:real->real) =
    beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
      (ring_pow (beal_jets_prism_ring P) (beal_jets_prism_coeta k P s) j)
      (beal_jets_frame_block L P b tt si (FST s) j g)`;;

(* A jet is a bounded probe *)
let BEAL_JETS_FRAME_JET = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ beal_jets_strip b g
        ==> beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_jet L k P b tt si s j g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_jet; BEAL_JETS_FRAME_BLOCK]);;

let BEAL_JETS_FRAME_STABLE_JET = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ beal_jets_strip b g
        ==> beal_pc_b_probe_stable L si (beal_jets_frame_x tt)
              (beal_jets_frame_jet L k P b tt si s j g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_jet;
    BEAL_JETS_COEFF_STABLE_STAR; BEAL_JETS_FRAME_BLOCK; BEAL_JETS_FRAME_STABLE_BLOCK]);;

let BEAL_JETS_FRAME_JET_LE_BLOCK = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ beal_jets_strip b g
        ==> beal_pc_probe_le (beal_jets_frame_jet L k P b tt si s j g)
                             (beal_jets_frame_block L P b tt si (FST s) j g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_jet; BEAL_JETS_COEFF_STAR_LE;
    BEAL_JETS_FRAME_BLOCK; BEAL_JETS_FRAME_STABLE_BLOCK]);;

let BEAL_JETS_FRAME_JET_LE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ beal_jets_strip b g
        ==> beal_pc_probe_le (beal_jets_frame_jet L k P b tt si s j g)
                             (beal_jets_frame_f tt si g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
  EXISTS_TAC
   `beal_jets_frame_block L (P:beal_prism) b (tt:beal_frame) si
      (FST(s:num#(K->complex))) j g` THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_JET_LE_BLOCK; BEAL_JETS_FRAME_BLOCK_LE]);;

let BEAL_JETS_FRAME_JET_BOT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num).
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k
        ==> beal_jets_frame_jet L k P b tt si s j beal_jets_strip_bot =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_jet; BEAL_JETS_FRAME_BLOCK_BOT;
    BEAL_JETS_COEFF_STAR_BOT]);;

(* Jets are monotone in the strip *)
let BEAL_JETS_FRAME_JET_MONO = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) f g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip_le f g
        ==> beal_pc_probe_le (beal_jets_frame_jet L k P b tt si s j f)
                             (beal_jets_frame_jet L k P b tt si s j g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_jet; BEAL_JETS_COEFF_STAR_MONO;
    BEAL_JETS_FRAME_BLOCK; BEAL_JETS_FRAME_BLOCK_MONO]);;

let BEAL_JETS_FRAME_CEIL_JET = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) g t.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ beal_jets_strip b g /\
        beal_jets_strip_ceil g t
        ==> beal_pc_b_probe_ceil L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_jet L k P b tt si s j g) t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_OF_LE THEN
  EXISTS_TAC `beal_jets_frame_f (tt:beal_frame) si g` THEN ASM_SMT_TAC[BEAL_JETS_FRAME_CEIL_F;
    beal_jets_strip_ceil; BEAL_JETS_FRAME_JET_LE]);;

let BEAL_JETS_FRAME_JET_COOL = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) g t.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ beal_jets_strip b g /\ &0 <= t
        ==> beal_pc_b_probe_cool L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_jet L k P b tt si s j g) t =
            beal_jets_frame_jet L k P b tt si s j (beal_jets_strip_cool g t)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_jet; BEAL_JETS_COEFF_COOL_STAR;
    beal_jets_frame_block; BEAL_JETS_FRAME_F_COOL]);;

let BEAL_JB_JET_RING_SQ = prove
 (`!(r:A ring) c e.
        c IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_mul r (ring_pow r c 2) e = ring_mul r (ring_mul r c e) c`,
  RING_TAC);;

let BEAL_JETS_FRAME_CANCEL = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_eta P s) (beal_jets_frame_jet L k P b tt si s 2 g) =
            beal_jets_frame_jet L k P b tt si s 1 g`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_jet; GSYM BEAL_JETS_COEFF_STAR_MUL;
    BEAL_JETS_FRAME_BLOCK] THEN
  ASM_SMT_TAC[BEAL_JB_JET_RING_SQ; BEAL_JETS_PRISM_COETA_MUL; BEAL_JETS_COEFF_STAR_MUL;
    BEAL_JETS_FRAME_CANCEL_BLOCK; RING_POW_1; BEAL_JETS_PRISM_XI; BEAL_JETS_PRISM_ETA;
    BEAL_JETS_PRISM_COETA; BEAL_JETS_FRAME_BLOCK]);;

let BEAL_JETS_FRAME_ONE_LE_TWO = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ beal_jets_strip b g
        ==> beal_pc_probe_le (beal_jets_frame_jet L k P b tt si s 1 g)
                             (beal_jets_frame_jet L k P b tt si s 2 g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_CANCEL; BEAL_JETS_COEFF_STAR_LE; BEAL_JETS_FRAME_JET;
    BEAL_JETS_FRAME_STABLE_JET; BEAL_JETS_PRISM_ETA]);;

let BEAL_JETS_FRAME_JET_TEICH = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) z g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ beal_jets_prism_is_teich P z /\
        ~(z = ring_0 (beal_jets_prism_ring P)) /\
        beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              z (beal_jets_frame_jet L k P b tt si s j g) =
            beal_jets_frame_jet L k P b tt si s j
              (beal_jets_strip_tilt g (beal_jets_prism_w p av P s z))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  ASM_SMT_TAC[beal_jets_frame_jet; BEAL_JETS_COEFF_STAR_SWAP; BEAL_JETS_FRAME_BLOCK; RING_POW;
    BEAL_JETS_PRISM_COETA; BEAL_JETS_PRISM_IS_TEICH;
    BEAL_JETS_FRAME_BLOCK_TEICH]);;

let BEAL_JETS_FRAME_JET_EQ_KER = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        j <= 2 /\ beal_jets_strip b g
        ==> beal_jets_frame_jet L k P b tt si s j g =
            beal_jets_coeff_ker L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (ring_pow (beal_jets_prism_ring P) (beal_jets_prism_eta P s) j)
              (beal_jets_frame_f tt si g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  BEAL_JETS_FRAME_SIMP_TAC[beal_jets_frame_jet; beal_jets_frame_block;
    GSYM BEAL_JETS_COEFF_STAR_MUL] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_FULL_KER_FACTOR THEN
  REPEAT CONJ_TAC THEN
  TRY BEAL_JETS_FRAME_SIDE_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_FULL];
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_BUDGET_BIG) THEN ASM_ARITH_TAC;
    BEAL_JETS_FRAME_SIMP_TAC[GSYM BEAL_JETS_PRISM_COETA_MUL; RING_MUL_POW]]);;

let BEAL_JETS_FRAME_KILL_JET = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        j <= 2 /\ beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (ring_pow (beal_jets_prism_ring P) (beal_jets_prism_eta P s) j)
              (beal_jets_frame_jet L k P b tt si s j g) =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_FRAME_JET_EQ_KER;
    BEAL_JETS_COEFF_KILL_KER]);;

let BEAL_JETS_FRAME_STAR_CONGR = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) a c g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        j <= 2 /\
        a IN ring_carrier (beal_jets_prism_ring P) /\
        c IN ring_carrier (beal_jets_prism_ring P) /\
        ring_divides (beal_jets_prism_ring P)
          (ring_pow (beal_jets_prism_ring P) (beal_jets_prism_eta P s) j)
          (ring_sub (beal_jets_prism_ring P) a c) /\
        beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              a (beal_jets_frame_jet L k P b tt si s j g) =
            beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              c (beal_jets_frame_jet L k P b tt si s j g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_STAR_CONGR THEN EXISTS_TAC `beal_jets_prism_ring (P:beal_prism)`
    THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_JET; BEAL_JETS_COEFF_KILL_DVD; RING_SUB; BEAL_JETS_FRAME_KILL_JET;
    RING_POW; BEAL_JETS_PRISM_ETA]);;

let BEAL_JETS_FRAME_ONE_EQ_KER = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_jets_frame_jet L k P b tt si s 1 g =
            beal_jets_coeff_ker L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_eta P s) (beal_jets_frame_f tt si g)`,
  ASM_SIMP_TAC[BEAL_JETS_FRAME_JET_EQ_KER; ARITH; RING_POW_1; BEAL_JETS_PRISM_ETA]);;

let BEAL_JETS_FRAME_ONE_EQ_GHOST = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_jets_frame_jet L k P b tt si s 1 g =
            beal_jets_frame_ghost tt s si g`,
  ASM_SMT_TAC[BEAL_JETS_FRAME_ONE_EQ_KER; BEAL_JETS_FRAME_GHOST_EQ_KER]);;

let BEAL_JETS_FRAME_KILL_ONE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_eta P s) (beal_jets_frame_jet L k P b tt si s 1 g) =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_FRAME_ONE_EQ_KER;
    BEAL_JETS_COEFF_KILL_KER]);;

let BEAL_JETS_FRAME_CAP_ONE = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_jet L k P b tt si s 1 g) =
            beal_jets_strip_area g`,
  ASM_SMT_TAC[BEAL_JETS_FRAME_ONE_EQ_GHOST; BEAL_JETS_FRAME_CAP_GHOST]);;

let BEAL_JETS_FRAME_CAP_MIXED = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s f g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip_le g f
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_pc_probe_sup (beal_jets_frame_jet L k P b tt si s 1 f)
                                 (beal_jets_frame_jet L k P b tt si s 2 g)) =
            beal_jets_strip_area f + beal_jets_strip_area g`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  SUBGOAL_THEN
   `beal_jets_prism_eta (P:beal_prism) (s:num#(K->complex)) IN
    ring_carrier (beal_jets_prism_ring P)`
  ASSUME_TAC THENL [BEAL_JETS_FRAME_SIDE_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM(beal_jets_frame_law BEAL_JETS_COEFF_CAP_ADD); BEAL_JETS_FRAME_JET;
    BEAL_PC_B_PROBE_SUP; BEAL_JETS_COEFF_STAR_SUP; BEAL_JETS_FRAME_KILL_ONE;
    BEAL_JETS_FRAME_CANCEL] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_BOT_SUP; BEAL_JETS_FRAME_JET] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `beal_jets_frame_x (tt:beal_frame)`;
    `beal_jets_prism_ring (P:beal_prism)`;
    `beal_jets_frame_c (tt:beal_frame)`;
    `beal_jets_prism_eta (P:beal_prism) (s:num#(K->complex))`;
    `beal_pc_probe_sup
      (beal_jets_frame_jet L (k:K ring) (P:beal_prism) b (tt:beal_frame) si
         s 1 f)
      (beal_jets_frame_jet L k P b tt si s 2 g)`;
    `beal_jets_frame_f (tt:beal_frame) si f`]
   BEAL_JETS_COEFF_KER_INTERVAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_JET; BEAL_JETS_FRAME_F; BEAL_PC_B_PROBE_SUP] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_JETS_FRAME_ONE_EQ_KER; BEAL_PC_PROBE_LE_SUP_LEFT];
      MATCH_MP_TAC BEAL_PC_PROBE_SUP_LE THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_JETS_FRAME_JET_LE];
        MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
        EXISTS_TAC `beal_jets_frame_f (tt:beal_frame) si g` THEN
        ASM_SMT_TAC[BEAL_JETS_FRAME_JET_LE; BEAL_JETS_FRAME_F_MONO]]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_ONE_EQ_KER; BEAL_JETS_FRAME_CAP_ONE]);;

let BEAL_JETS_FRAME_CAP_TWO = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_jet L k P b tt si s 2 g) =
            &2 * beal_jets_strip_area g`,
  ASM_SMT_TAC[BEAL_JETS_FRAME_CAP_MIXED; BEAL_JETS_STRIP_LE_REFL; BEAL_PC_PROBE_SUP_EQ_RIGHT;
    BEAL_JETS_FRAME_ONE_LE_TWO]);;

let BEAL_JETS_FRAME_JET_ZERO = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g
        ==> beal_jets_frame_jet L k P b tt si s 0 g =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_KILL_JET; ring_pow; BEAL_JETS_COEFF_STAR_ONE;
    BEAL_JETS_FRAME_JET]);;

let BEAL_JETS_FRAME_CAP_JET = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        j <= 2 /\ beal_jets_strip b g
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_jet L k P b tt si s j g) =
            &j * beal_jets_strip_area g`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_JET_ZERO; BEAL_PC_B_PROBE_CAP_BOT; BEAL_JETS_FRAME_CAP_ONE;
    BEAL_JETS_FRAME_CAP_TWO]);;

(* First-layer pull sees the valuation of a coefficient *)
let BEAL_JETS_FRAME_ONE_SCALAR = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s a g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        a IN ring_carrier (beal_jets_prism_ring P) /\
        ~(beal_jets_prism_ev P s a = ring_0 (pbeal_cp av)) /\
        beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              a (beal_jets_frame_jet L k P b tt si s 1 g) =
            beal_jets_frame_jet L k P b tt si s 1
              (beal_jets_strip_tilt g (beal_jets_prism_w p av P s a))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MP_TAC(ISPEC `s:num#(K->complex)` (beal_jets_frame_law BEAL_JETS_PRISM_EV)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:num#(K->complex)`; `a:R`] (beal_jets_frame_law BEAL_JETS_PRISM_EV_IN)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:num#(K->complex)`; `a:R`]
    (beal_jets_frame_law BEAL_JETS_PRISM_NORM_EV_LE_ONE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`FST(s:num#(K->complex))`; `SND(s:num#(K->complex))`;
    `beal_jets_prism_ev (P:beal_prism) (s:num#(K->complex)) a`]
    (beal_jets_frame_law BEAL_JETS_PRISM_EV_TEICH)) THEN
  ASM_REWRITE_TAC[GSYM BEAL_JETS_PRISM_SLOT_SND] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`;
    `FST(s:num#(K->complex))`;
    `beal_jets_prism_ev (P:beal_prism) (s:num#(K->complex)) a`]
   BEAL_JETS_PRISM_IS_TEICH_TEICH) THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `z = beal_jets_prism_teich (P:beal_prism) (FST(s:num#(K->complex)))
          (beal_jets_prism_ev P s a)` THEN
  SUBGOAL_THEN
   `beal_jets_prism_w p av (P:beal_prism) (s:num#(K->complex)) z =
    beal_jets_prism_w p av P s a`
  ASSUME_TAC THENL [ASM_SIMP_TAC[beal_jets_prism_w]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides (beal_jets_prism_ring (P:beal_prism))
      (ring_pow (beal_jets_prism_ring P)
         (beal_jets_prism_eta P (s:num#(K->complex))) 1)
      (ring_sub (beal_jets_prism_ring P) a z)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `beal_jets_prism_eta (P:beal_prism) (s:num#(K->complex)) IN
      ring_carrier (beal_jets_prism_ring P)`
    ASSUME_TAC THENL [BEAL_JETS_FRAME_SIDE_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[RING_POW_1; BEAL_JETS_PRISM_KER; RING_SUB; RING_HOMOMORPHISM_SUB; RING_SUB_REFL;
      BEAL_JETS_PRISM_IS_TEICH];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_STAR_CONGR; BEAL_JETS_FRAME_JET_TEICH; BEAL_JETS_PRISM_IS_TEICH;
    RING_HOMOMORPHISM_0]);;

let BEAL_JETS_FRAME_CAP_STAR_TWO = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si s a g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        a IN ring_carrier (beal_jets_prism_ring P) /\
        beal_jets_strip b g
        ==> &2 *
            beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 a (beal_jets_frame_jet L k P b tt si s 1 g)) <=
            beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 a (beal_jets_frame_jet L k P b tt si s 2 g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`si:beal_sector`; `beal_jets_prism_eta (P:beal_prism) (s:num#(K->complex))`;
    `beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
       a (beal_jets_frame_jet L (k:K ring) (P:beal_prism) b
            (tt:beal_frame) si s 2 g)`]
   (beal_jets_frame_law BEAL_JETS_COEFF_CAP_ADD)) THEN
  BEAL_JETS_FRAME_SIMP_TAC[BEAL_JETS_FRAME_JET] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  BEAL_JETS_FRAME_SIMP_TAC
   [BEAL_JETS_COEFF_STAR_SWAP; BEAL_JETS_FRAME_CANCEL; BEAL_JETS_FRAME_JET] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> &2 * x <= x + y`) THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_CAP_MONO THEN
  BEAL_JETS_FRAME_SIMP_TAC
   [BEAL_JETS_FRAME_JET; BEAL_JETS_COEFF_LE_KER; BEAL_JETS_COEFF_STAR_MONO;
    BEAL_JETS_FRAME_ONE_LE_TWO; BEAL_JETS_COEFF_STAR_SWAP;
    BEAL_JETS_FRAME_KILL_ONE; BEAL_JETS_COEFF_STAR_BOT]);;

let BEAL_JETS_FRAME_LE_CAP_STAR_JET = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) a g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        j <= 2 /\
        a IN ring_carrier (beal_jets_prism_ring P) /\
        ~(beal_jets_prism_ev P s a = ring_0 (pbeal_cp av)) /\
        beal_jets_strip b g
        ==> &j *
            beal_jets_strip_area
              (beal_jets_strip_tilt g (beal_jets_prism_w p av P s a)) <=
            beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 a (beal_jets_frame_jet L k P b tt si s j g))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_JETS_FRAME_CAP_ONE; GSYM BEAL_JETS_FRAME_ONE_SCALAR;
    BEAL_JETS_STRIP_TILT] THEN
  SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;
    ASM_SMT_TAC[BEAL_PC_B_PROBE_CAP_NONNEG; BEAL_JETS_COEFF_STAR; BEAL_JETS_FRAME_JET;
      BEAL_JETS_STRIP_TILT];
    ASM_SIMP_TAC[REAL_MUL_LID; REAL_LE_REFL; BEAL_JETS_STRIP_TILT];
    ASM_SMT_TAC[BEAL_JETS_FRAME_CAP_STAR_TWO; BEAL_JETS_STRIP_TILT]]);;

let BEAL_JETS_FRAME_JET_UNIT = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (j:num) a g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        j <= 2 /\
        a IN ring_carrier (beal_jets_prism_ring P) /\
        pbeal_cnorm av (beal_jets_prism_ev P s a) = &1 /\
        beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              a (beal_jets_frame_jet L k P b tt si s j g) =
            beal_jets_frame_jet L k P b tt si s j g`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  SUBGOAL_THEN
   `beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i))
      (beal_jets_frame_jet L (k:K ring) (P:beal_prism) b (tt:beal_frame) si
         s j g)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_JET];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_EQ_OF_CAP_LE THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_series`; `si:beal_sector`;
    `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [beal_jets_frame_coeff BEAL_JETS_COEFF_STAR;
    ASM_SMT_TAC[BEAL_JETS_COEFF_STAR_LE; BEAL_JETS_FRAME_STABLE_JET];
    ALL_TAC] THEN
  beal_jets_frame_inst
   [`s:num#(K->complex)`; `j:num`; `a:R`; `g:real->real`]
   BEAL_JETS_FRAME_LE_CAP_STAR_JET THEN
  ASM_SMT_TAC[BEAL_JETS_FRAME_CAP_JET; beal_jets_prism_w; lib_rlog; LOG_1;
    BEAL_JETS_STRIP_TILT_ZERO; PBEAL_M4_CP_NORM_0]);;

type_invention_error := false;;
