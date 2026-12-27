(* ========================================================================= *)
(* The ENVELOPE of a clearing in a frame (the second-order jets of all       *)
(* branches at one shift, aligned under one profile and pulled by the common *)
(* pivot coefficient of the clearing); it dominates a block profile with     *)
(* tilted strip, and its capacity is bounded with the discriminant saving.   *)
(*                                                                           *)
(*   beal_jets_frame_envelope L k P b tt m cl si g                           *)
(*                                the envelope (BEAL_JETS_FRAME_ENVELOPE: a  *)
(*                                bounded probe)                             *)
(*   BEAL_JETS_FRAME_LE_ENVELOPE  the jet of a branch, pulled by the pivot   *)
(*                                coefficient, is below the envelope         *)
(*   BEAL_JETS_CLEARING_CONTAINS  the envelope dominates a block profile     *)
(*   BEAL_JETS_CLEARING_CONTACTS  the contacts of all branches at one shift  *)
(*                                against the discriminant                   *)
(*   BEAL_JETS_CLEARING_DISCOUNT  capacity with the discriminant saving      *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_clear.ml, _aligned.ml, _bridge.ml).        *)
(* - The input s puts the file at the type complex: k:complex ring, emb,     *)
(*   s:beal_input, v IN tr_arith_fin_place k; the prime is                   *)
(*   tr_arith_fin_place_res_prime k v and THE PLACE DATUM IS THAT OF THE     *)
(*   INPUT, (\x. x, emb v), as in Beal/beal_jet_bounds_clear.ml: the prism   *)
(*   has beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P (its *)
(*   type written out) and the clearing is cl:beal_clearing with             *)
(*   beal_jets_clearing k emb s v P m cl. THE COMPLEX BLOCK of hypotheses of *)
(*   the statements with an input:                                           *)
(*       beal_spectral_field k /\ beal_spectral_place_emb k emb /\           *)
(*       beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\         *)
(*       beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P      *)
(*   and a frame tt has the frame block of Beal/beal_jet_bounds_curved.ml at *)
(*   p = tr_arith_fin_place_res_prime k v, av = emb v:                       *)
(*       beal_pc_series L /\                                                 *)
(*       beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\            *)
(*       beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b  *)
(*         tt                                                                *)
(* - beal_jets_frame_envelope: the definition is generic in the field; its   *)
(*   arguments are L, what the joint needs (k, P, b), the frame tt, the      *)
(*   shift m, then the clearing cl, the sector si and g. The set of the      *)
(*   branches is complex_embeddings k, and the branches at the shift m are   *)
(*   \sg. (m,sg) (as in Beal/beal_jet_bounds_separation.ml); the pivot       *)
(*   coefficient and the Z of the clearing are beal_jets_clearing_a cl,      *)
(*   beal_jets_clearing_big_z cl; the delta of the input at v is             *)
(*   beal_spectral_input_delta k s v; the degree of the field over Q is      *)
(*   extension_degree (subfield_generated k {},k) I; the logarithm of the    *)
(*   absolute value of the discriminant at v is lib_rlog                     *)
(*   (tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant   *)
(*   k))) (as in Beal/beal_jet_bounds_jet_laws.ml).                          *)
(* - BEAL_JETS_CLEARING_CONTAINS and _DISCOUNT are of the form: there is a   *)
(*   constant, uniform in the budget, the series and the frame. The          *)
(*   existential is over B resp. H, the universal quantifier inside over b,  *)
(*   L, tt, si, g (and D). The constant is given for the types I, A of L,    *)
(*   which are type variables of the theorem.                                *)
(* - THE ORDER. BEAL_JETS_CLEARING_CONTACTS has a linear order of the        *)
(*   branches as an argument: lt with beal_jets_linear_order                 *)
(*   (complex_embeddings k) lt, passed to beal_jets_prism_contacts. The      *)
(*   proof of BEAL_JETS_CLEARING_DISCOUNT takes beal_jb_order_lt             *)
(*   (BEAL_JB_ORDER_LT), the same lt for BEAL_JETS_CLEARING_CONTACTS and for *)
(*   BEAL_JETS_FRAME_CAP_STAR_JOINT; its statement does not mention an       *)
(*   order.                                                                  *)
(* - BEAL_JETS_CLEARING_CONTACTS uses no input: it is stated for a generic   *)
(*   field and a place datum (e,av), as Beal/beal_jet_bounds_bridge.ml.      *)
(* - In BEAL_JETS_FRAME_LE_ENVELOPE the branch sg is in                      *)
(*   complex_embeddings k.                                                   *)
(* Inputs: Beal/beal_jet_bounds_clear.ml (clearings),                        *)
(* Beal/beal_jet_bounds_aligned.ml (joint, charge, contacts),                *)
(* Beal/beal_jet_bounds_bridge.ml (BEAL_JETS_DISCR_NORM),                    *)
(* Beal/beal_jet_bounds_support_order.ml (the chosen linear order, for the   *)
(* proof of BEAL_JETS_CLEARING_DISCOUNT).                                    *)
(* The proofs. BEAL_JETS_CLEARING_CONTAINS from BEAL_JETS_PRISM_BEZOUT at    *)
(* depth 2 (the constant is the valuation of the Teichmuller element at one  *)
(* branch, an embedding chosen by COMPLEX_EMBEDDINGS_NONEMPTY),              *)
(* BEAL_JETS_FRAME_BLOCK_TEICH, BEAL_JETS_FRAME_KILL_BLOCK with              *)
(* BEAL_JETS_COEFF_KILL_DVD and BEAL_JETS_COEFF_STAR_CONGR, _STAR_SUM,       *)
(* _STAR_ANTI, _STAR_MUL and BEAL_JETS_FRAME_LE_ENVELOPE;                    *)
(* BEAL_JETS_CLEARING_CONTACTS from BEAL_JETS_PRISM_CONTACT_DISCR with       *)
(* BEAL_JETS_DISCR_NORM; BEAL_JETS_CLEARING_DISCOUNT from                    *)
(* BEAL_JETS_FRAME_CAP_STAR_JOINT at the order beal_jb_order_lt,             *)
(* BEAL_JETS_CLEARING_A_W, COMPLEX_EMBEDDINGS_HAS_SIZE and                   *)
(* BEAL_JETS_CLEARING_CONTACTS at the place datum of the input               *)
(* (BEAL_PLACE_ABS_EMB_ID).                                                  *)
(* Arithmetic priority: real. The natural-number binder m is annotated.      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_clear.ml";;
needs "Beal/beal_jet_bounds_aligned.ml";;
needs "Beal/beal_jet_bounds_bridge.ml";;
needs "Beal/beal_jet_bounds_support_order.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The envelope of a clearing.                                               *)
(* ------------------------------------------------------------------------- *)

let beal_jets_frame_envelope = new_definition
 `beal_jets_frame_envelope (L:beal_series) (k:K ring) (P:beal_prism)
                           (b:beal_budget) (tt:beal_frame) (m:num)
                           (cl:beal_clearing) (si:beal_sector)
                           (g:real->real) =
    beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
      (beal_jets_clearing_a cl)
      (beal_jets_frame_joint L k P b tt si 2 (complex_embeddings k)
         (\sg. (m,sg)) g)`;;

(* The envelope is a bounded probe *)
let BEAL_JETS_FRAME_ENVELOPE = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt (m:num) (cl:beal_clearing) si g.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_clearing k emb s v P m cl /\ beal_jets_strip b g
        ==> beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_envelope L k P b tt m cl si g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_CLEARING_A) THEN
  REWRITE_TAC[beal_jets_frame_envelope] THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_STAR THEN
  FIRST_ASSUM(fun th ->
    let hd,args = strip_comb(concl th) in
    if is_const hd && fst(dest_const hd) = "beal_jets_coeff"
    then EXISTS_TAC (el 1 args) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_JETS_FRAME_JOINT THEN
  MAP_EVERY EXISTS_TAC
   [`tr_arith_fin_place_res_prime (k:complex ring) v`;
    `(emb:(complex->bool)->complex->real) v`] THEN
  ASM_REWRITE_TAC[BEAL_JETS_SLOT] THEN SIMP_TAC[]);;

let BEAL_JETS_FRAME_LE_ENVELOPE = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt (m:num) (cl:beal_clearing) si g sg.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_clearing k emb s v P m cl /\ beal_jets_strip b g /\
        sg IN complex_embeddings k
        ==> beal_pc_probe_le
              (beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 (beal_jets_clearing_a cl)
                 (beal_jets_frame_jet L k P b tt si (m,sg) 2 g))
              (beal_jets_frame_envelope L k P b tt m cl si g)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_CLEARING_A) THEN
  REWRITE_TAC[beal_jets_frame_envelope] THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_STAR_MONO THEN
  FIRST_ASSUM(fun th ->
    let hd,args = strip_comb(concl th) in
    if is_const hd && fst(dest_const hd) = "beal_jets_coeff"
    then EXISTS_TAC (el 1 args) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_JET; BEAL_JETS_SLOT];
    MATCH_MP_TAC BEAL_JETS_FRAME_JOINT THEN
    MAP_EVERY EXISTS_TAC
     [`tr_arith_fin_place_res_prime (k:complex ring) v`;
      `(emb:(complex->bool)->complex->real) v`] THEN
    ASM_REWRITE_TAC[BEAL_JETS_SLOT] THEN SIMP_TAC[];
    REWRITE_TAC[beal_jets_frame_joint] THEN
    ASM_SMT_TAC[BEAL_PC_B_PROBE_LE_FSUP]]);;

(* ------------------------------------------------------------------------- *)
(* The envelope against blocks; its capacity.                                *)
(* ------------------------------------------------------------------------- *)

(* The envelope dominates a block profile *)
let BEAL_JETS_CLEARING_CONTAINS = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_jets_clearing k emb s v P m cl
        ==> ?B. &0 <= B /\
                !(L:beal_series) b tt si g.
                    beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
                    m <= beal_jets_budget_shifts b /\ beal_jets_strip b g
                    ==> beal_pc_probe_le
                          (beal_jets_frame_block L P b tt si m 2
                             (beal_jets_strip_tilt g B))
                          (beal_jets_frame_envelope L k P b tt m cl si g)`,
  let cx = inst [`:complex`,`:K`] in
  let pv = `tr_arith_fin_place_res_prime (k:complex ring) v`
  and av = `(emb:(complex->bool)->complex->real) v` in
  let coeff_inst tms th =
    MP_TAC(ISPECL
     (map cx [`L:beal_series`; `si:beal_sector`;
              `beal_jets_frame_x (tt:beal_frame)`;
              `beal_jets_prism_ring (P:beal_prism)`;
              `beal_jets_frame_c (tt:beal_frame)`] @ map cx tms) th) THEN
    ASM_REWRITE_TAC[]
  and frame_inst tms th =
    MP_TAC(ISPECL
     (map cx [`L:beal_series`; `k:K ring`] @ [pv; av] @
      map cx [`P:beal_prism`; `b:beal_budget`; `tt:beal_frame`;
              `si:beal_sector`] @ map cx tms) th) THEN
    ASM_REWRITE_TAC[ARITH] in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `sg0:complex->complex`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_CLEARING_A) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_CLEARING_A_NE) THEN
  MP_TAC(ISPECL
   [`k:complex ring`; pv; av; cx `P:beal_prism`; `m:num`;
    cx `beal_jets_clearing_a (cl:beal_clearing)`; `2`]
   BEAL_JETS_PRISM_BEZOUT) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:R` (X_CHOOSE_THEN `x:R` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN (cx `(z:R) IN ring_carrier (beal_jets_prism_ring (P:beal_prism))`)
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_PRISM_IS_TEICH];
    ALL_TAC] THEN
  EXISTS_TAC
   (mk_comb(mk_comb(mk_comb(mk_comb(mk_comb(
      cx `beal_jets_prism_w:num->(complex->real)->beal_prism->num#(K->complex)->R->real`,
      pv),av),cx `P:beal_prism`),`(m:num,sg0:complex->complex)`),`z:R`)) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_PRISM_W_NONNEG; BEAL_JETS_SLOT];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  (* the typing of the elements of the prism ring *)
  SUBGOAL_THEN
   (cx `beal_jets_prism_xi (P:beal_prism) m IN
        ring_carrier (beal_jets_prism_ring P) /\
        (!sg. sg IN complex_embeddings (k:K ring)
              ==> beal_jets_prism_coeta k P (m,sg) IN
                  ring_carrier (beal_jets_prism_ring P))`)
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_PRISM_XI; BEAL_JETS_PRISM_COETA; BEAL_JETS_SLOT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cx `!h. h IN complex_embeddings (k:K ring)
            ==> ring_pow (beal_jets_prism_ring (P:beal_prism))
                  (beal_jets_prism_coeta k P (m,h)) 2 IN
                ring_carrier (beal_jets_prism_ring P) /\
                ring_mul (beal_jets_prism_ring P)
                  (ring_pow (beal_jets_prism_ring P)
                     (beal_jets_prism_coeta k P (m,h)) 2)
                  (beal_jets_clearing_a (cl:beal_clearing)) IN
                ring_carrier (beal_jets_prism_ring P) /\
                ring_mul (beal_jets_prism_ring P)
                  (ring_mul (beal_jets_prism_ring P)
                     (ring_pow (beal_jets_prism_ring P)
                        (beal_jets_prism_coeta k P (m,h)) 2)
                     (beal_jets_clearing_a (cl:beal_clearing)))
                  (x:R) IN
                ring_carrier (beal_jets_prism_ring P)`)
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_POW];
    ALL_TAC] THEN
  (* the block, a stable bounded probe killed by xi^2 *)
  frame_inst [`m:num`; `2`; `g:real->real`] BEAL_JETS_FRAME_BLOCK THEN
  DISCH_TAC THEN
  frame_inst [`m:num`; `2`; `g:real->real`] BEAL_JETS_FRAME_STABLE_BLOCK THEN
  DISCH_TAC THEN
  frame_inst [`m:num`; `2`; `g:real->real`] BEAL_JETS_FRAME_KILL_BLOCK THEN
  DISCH_TAC THEN
  (* BEAL_JETS_FRAME_BLOCK_TEICH, backwards *)
  frame_inst [`m:num`; `2`; `(m:num,sg0:K->complex)`; `z:R`; `g:real->real`]
    BEAL_JETS_FRAME_BLOCK_TEICH THEN
  ASM_REWRITE_TAC[BEAL_JETS_SLOT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  (* BEAL_JETS_COEFF_STAR_CONGR with BEAL_JETS_COEFF_KILL_DVD *)
  ABBREV_TAC
   (cx `sm:R =
        ring_sum (beal_jets_prism_ring (P:beal_prism))
          (complex_embeddings (k:K ring))
          (\h. ring_mul (beal_jets_prism_ring P)
                 (ring_mul (beal_jets_prism_ring P)
                    (ring_pow (beal_jets_prism_ring P)
                       (beal_jets_prism_coeta k P (m,h)) 2)
                    (beal_jets_clearing_a (cl:beal_clearing)))
                 x)`) THEN
  SUBGOAL_THEN (cx `(sm:R) IN ring_carrier (beal_jets_prism_ring (P:beal_prism))`)
  ASSUME_TAC THENL [EXPAND_TAC "sm" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  coeff_inst
   [`ring_pow (beal_jets_prism_ring (P:beal_prism)) (beal_jets_prism_xi P m) 2`;
    `ring_sub (beal_jets_prism_ring (P:beal_prism)) z sm`;
    `beal_jets_frame_block (L:beal_series) (P:beal_prism) b (tt:beal_frame)
       si m 2 g`] BEAL_JETS_COEFF_KILL_DVD THEN
  ASM_SIMP_TAC[RING_POW; RING_SUB] THEN DISCH_TAC THEN
  coeff_inst
   [`z:R`; `sm:R`;
    `beal_jets_frame_block (L:beal_series) (P:beal_prism) b (tt:beal_frame)
       si m 2 g`] BEAL_JETS_COEFF_STAR_CONGR THEN
  DISCH_THEN SUBST1_TAC THEN
  (* BEAL_JETS_COEFF_STAR_SUM and the finite sup *)
  coeff_inst
   [`complex_embeddings (k:K ring)`;
    `\h:K->complex.
        ring_mul (beal_jets_prism_ring (P:beal_prism))
          (ring_mul (beal_jets_prism_ring P)
             (ring_pow (beal_jets_prism_ring P)
                (beal_jets_prism_coeta (k:K ring) P (m,h)) 2)
             (beal_jets_clearing_a (cl:beal_clearing)))
          (x:R)`;
    `beal_jets_frame_block (L:beal_series) (P:beal_prism) b (tt:beal_frame)
       si m 2 g`] BEAL_JETS_COEFF_STAR_SUM THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
    EXISTS_TAC (rand(concl th)) THEN REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   (cx `beal_pc_b_probe (L:beal_series) si
          (\i. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i))
          (beal_jets_frame_envelope L (k:K ring) (P:beal_prism) b tt m
             (cl:beal_clearing) si g)`)
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_ENVELOPE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_FSUP_LE] THEN
  X_GEN_TAC `sg:complex->complex` THEN DISCH_TAC THEN
  (* _STAR_ANTI, _STAR_MUL, the jet and BEAL_JETS_FRAME_LE_ENVELOPE *)
  MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
  EXISTS_TAC
   (cx `beal_jets_coeff_star (L:beal_series) si
          (beal_jets_frame_x (tt:beal_frame)) (beal_jets_frame_c tt)
          (ring_mul (beal_jets_prism_ring (P:beal_prism))
             (ring_pow (beal_jets_prism_ring P)
                (beal_jets_prism_coeta (k:K ring) P (m,sg)) 2)
             (beal_jets_clearing_a (cl:beal_clearing)))
          (beal_jets_frame_block L P b tt si m 2 g)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_COEFF_STAR_ANTI THEN
    EXISTS_TAC (cx `beal_jets_prism_ring (P:beal_prism)`) THEN
    ASM_SMT_TAC[RING_DIVIDES_RMUL; RING_DIVIDES_REFL];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_JETS_COEFF_STAR_MUL; BEAL_JETS_FRAME_LE_ENVELOPE; beal_jets_frame_jet;
    FST]);;

(* The contacts of all branches at one shift against the discriminant        *)
(* (generic field, place datum (e,av); lt the order of the branches)         *)
let BEAL_JETS_CLEARING_CONTACTS = prove
 (`!(k:K ring) v e av (P:beal_prism) lt (m:num).
        beal_place_abs_emb k v e av /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) av P /\
        beal_jets_linear_order (complex_embeddings k) lt
        ==> --(lib_rlog (tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k)))) /
            beal_jets_factor (tr_arith_fin_place_res_prime k v) m <=
            &2 * beal_jets_prism_contacts (tr_arith_fin_place_res_prime k v)
                   av P lt (complex_embeddings k) (\sg. (m,sg))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP BEAL_JETS_DISCR_NORM) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `tr_arith_fin_place_res_prime (k:K ring) v`;
    `av:complex->real`; `P:beal_prism`; `lt:(K->complex)->(K->complex)->bool`;
    `m:num`] BEAL_JETS_PRISM_CONTACT_DISCR) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[beal_jets_prism_contacts; beal_jets_prism_w; beal_jets_factor;
              real_div; SUM_RMUL; SUM_NEG] THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; REAL_LE_INV_EQ; REAL_POW_LE]);;

(* Capacity with the discriminant saving *)
let BEAL_JETS_CLEARING_DISCOUNT = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_jets_clearing k emb s v P m cl
        ==> ?H. !(L:beal_series) b tt si g D.
                    beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
                    m <= beal_jets_budget_shifts b /\ beal_jets_strip b g /\
                    beal_jets_strip_high g D H
                    ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
                          (beal_jets_frame_envelope L k P b tt m cl si g) <=
                        &(extension_degree (subfield_generated k {},k) I) *
                        (&2 * beal_jets_strip_area g -
                         &2 * ((beal_jets_clearing_big_z cl +
                                beal_spectral_input_delta k s v) /
                               beal_jets_factor (tr_arith_fin_place_res_prime k v) m) *
                         beal_band_width D) +
                        &2 * (lib_rlog
                               (tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k))) /
                              beal_jets_factor (tr_arith_fin_place_res_prime k v) m) *
                        beal_band_width D`,
  let cx = inst [`:complex`,`:K`] in
  let pv = `tr_arith_fin_place_res_prime (k:complex ring) v`
  and av = `(emb:(complex->bool)->complex->real) v` in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_NUMBER_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_CLEARING_A) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_CLEARING_A_NE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_CLEARING_A_W) THEN
  (* the place datum of the input, and contacts at the chosen order *)
  SUBGOAL_THEN
   `beal_place_abs_emb k v (\x:complex. x)
      ((emb:(complex->bool)->complex->real) v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PLACE_ABS_EMB_ID; beal_spectral_field; beal_spectral_place_emb];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `v:complex->bool`; `\x:complex. x`; av;
    cx `P:beal_prism`;
    `beal_jb_order_lt:(complex->complex)->(complex->complex)->bool`;
    `m:num`] BEAL_JETS_CLEARING_CONTACTS) THEN
  ASM_REWRITE_TAC[BEAL_JB_ORDER_LT] THEN
  ABBREV_TAC
   (cx `ct = beal_jets_prism_contacts
               (tr_arith_fin_place_res_prime (k:K ring) v)
               ((emb:(K->bool)->complex->real) v) (P:beal_prism)
               beal_jb_order_lt (complex_embeddings k) (\sg. (m:num,sg))`) THEN
  DISCH_TAC THEN
  (* the charge of the pivot coefficient *)
  SUBGOAL_THEN
   `beal_jets_prism_charge (tr_arith_fin_place_res_prime k v)
          ((emb:(complex->bool)->complex->real) v)
          (P:beal_prism_cx)
          2 (complex_embeddings k) (\sg. (m:num,sg))
          (beal_jets_clearing_a (cl:beal_clearing)) =
        &2 * (&(extension_degree (subfield_generated k {},k) I) *
              ((beal_jets_clearing_big_z cl +
                beal_spectral_input_delta k s v) /
               beal_jets_factor (tr_arith_fin_place_res_prime k v) m))`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_jets_prism_charge] THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[SUM_CONST; SUM_EQ];
    ALL_TAC] THEN
  EXISTS_TAC
   `&2 pow 2 * ct +
    &2 * (&(extension_degree (subfield_generated (k:complex ring) {},k) I) *
          ((beal_jets_clearing_big_z (cl:beal_clearing) +
            beal_spectral_input_delta k s v) /
           beal_jets_factor (tr_arith_fin_place_res_prime k v) m))` THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_frame_envelope] THEN
  MP_TAC(ISPECL
   (map cx [`L:beal_series`; `k:K ring`] @ [pv; av] @
    map cx [`P:beal_prism`; `b:beal_budget`; `tt:beal_frame`;
            `si:beal_sector`; `2`;
            `beal_jb_order_lt:(K->complex)->(K->complex)->bool`;
            `complex_embeddings (k:K ring)`; `\sg:K->complex. (m:num,sg)`;
            `beal_jets_clearing_a (cl:beal_clearing)`; `g:real->real`;
            `D:beal_band`]) BEAL_JETS_FRAME_CAP_STAR_JOINT) THEN
  ASM_REWRITE_TAC[BEAL_JETS_SLOT; BEAL_JB_ORDER_LT; ARITH; PAIR_EQ] THEN
  ANTS_TAC THENL [SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `&0 <= beal_band_width D *
          (&2 * ct +
           lib_rlog (tr_arith_fin_place_abv (k:complex ring) v
                       (ring_of_int k (number_field_discriminant k))) /
           beal_jets_factor (tr_arith_fin_place_res_prime k v) m)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; BEAL_BAND_WIDTH_POS];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

type_invention_error := false;;
