(* ========================================================================= *)
(* Descent of the overlap meet to a precision fixed from U. The reduction    *)
(* of tuples of residues from a modulus to a divisor                         *)
(* (beal_jets_flag_overlap_lower); the multiplication of all coordinates by  *)
(* a natural number (beal_jets_flag_overlap_mul_all); a second jet of a low  *)
(* profile is killed by a power of p whose exponent depends only on the      *)
(* energy (BEAL_JETS_FLAG_OVERLAP_KILL_JET), hence so is the marker of       *)
(* height U (BEAL_JETS_FLAG_OVERLAP_KILL_MARKER), and the overlap meet is    *)
(* the pull, along the reduction of tuples, of a bounded probe on the        *)
(* tuples modulo p^(2e) with hi U <= e log p                                 *)
(* (BEAL_JETS_FLAG_OVERLAP_DESCEND).                                         *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_overlap_meet.ml:                           *)
(* beal_jets_flag_overlap_coord, the marker, the meet;                       *)
(* Beal/beal_jet_bounds_full_rank.ml and Beal/beal_jet_bounds_lowering.ml:   *)
(* beal_jets_reduce, beal_jets_down, beal_jets_mul_by).                      *)
(* - beal_jets_flag_overlap_lower is for any field type K and any index      *)
(*   set, a finite set J of idx: the tuples of residues modulo n are         *)
(*   beal_ix_pi_group J (\j. ring_additive_group (beal_stap_mod_ring k n)).  *)
(*   The arguments are k J m n with m dividing n, as for                     *)
(*   beal_jets_down k m n: the domain is the tuples modulo n, the target the *)
(*   tuples modulo m; m divides n is a hypothesis of the statements. The     *)
(*   value at i and x is the tuple                                           *)
(*   ixfun J (\j. beal_jets_down k m n i (ixapp J x j)), the same map for    *)
(*   every index i:I. At J = beal_sm_overlap_coords s the two groups are     *)
(*   beal_jets_flag_overlap_coord k s n and beal_jets_flag_overlap_coord k s *)
(*   m by definition.                                                        *)
(* - The statements on beal_jets_flag_overlap_lower have number_field k,     *)
(*   ~(n = 0) (the residue rings on codes), FINITE J.                        *)
(*   BEAL_JETS_FLAG_OVERLAP_LOWER says that the map is additive at every i;  *)
(*   BEAL_JETS_FLAG_OVERLAP_SURJ_LOWER is in the form that the pull laws ask *)
(*   (surjective on the carriers, eventually along any net), as              *)
(*   BEAL_JETS_SURJ_DOWN; BEAL_JETS_FLAG_OVERLAP_LOWER_MOD_O is for a family *)
(*   of integers x typed on J.                                               *)
(* - beal_jets_flag_overlap_mul_all k s N n multiplies every coordinate of   *)
(*   a tuple of beal_jets_flag_overlap_coord k s N by the natural number n:  *)
(*   beal_jets_mul_by k N (ring_of_num k n) i at each coordinate; the        *)
(*   modulus N is an argument (as for the constants of                       *)
(*   Beal/beal_jet_bounds_overlap_meet.ml).                                  *)
(*   BEAL_JETS_FLAG_OVERLAP_MUL_ALL says that the map is additive at every   *)
(*   i.                                                                      *)
(* - BEAL_JETS_FLAG_OVERLAP_KILL_JET does not use the input: it is stated    *)
(*   for an arbitrary frame with the frame block of                          *)
(*   Beal/beal_jet_bounds_curved.ml (any field type); the slot is            *)
(*   s IN beal_jets_slot k; the power of p in the ring of the prism is       *)
(*   ring_of_num (beal_jets_prism_ring P) (p EXP (e * 2)), and the bound of  *)
(*   the profile is &e * beal_jets_threshold p (FST s).                      *)
(* - BEAL_JETS_FLAG_OVERLAP_KILL_MARKER and _DESCEND are at the type         *)
(*   complex with the complex block and the frame block at the place         *)
(*   (Beal/beal_jet_bounds_mark.ml); the logarithm of the residue prime is   *)
(*   log(&(tr_arith_fin_place_res_prime k v)). The probe Q of                *)
(*   BEAL_JETS_FLAG_OVERLAP_DESCEND lives on the tuples modulo p^(e*2), the  *)
(*   family \i. beal_jets_flag_overlap_coord k s (p EXP (e * 2)); it carries *)
(*   its typing inside the existential.                                      *)
(* Inputs: Beal/beal_jet_bounds_overlap_meet.ml,                             *)
(* Beal/beal_jet_bounds_lowering.ml (BEAL_PC_B_PROBE_EXISTS_DESCEND,         *)
(* beal_jets_mul_by, BEAL_JETS_DOWN_KER, BEAL_JETS_FRAME_LIT_MUL_BY;         *)
(* through it beal_jets_reduce, beal_jets_down, BEAL_JETS_SURJ_DOWN,         *)
(* BEAL_JETS_DOWN_MOD_O, BEAL_JETS_FRAME_KILL_TEICH_P_POW,                   *)
(* beal_jets_threshold).                                                     *)
(* One lemma of the proofs: BEAL_JB_OVERLAP_DESCENT_KILL_WANT. The proofs    *)
(* use the lemmas and tactics BEAL_JB_OVERLAP_MEET_... of                    *)
(* Beal/beal_jet_bounds_overlap_meet.ml.                                     *)
(* Arithmetic priority: real. The natural-number binders m, n, N, e are      *)
(* annotated; p is fixed by the predicates.                                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_overlap_meet.ml";;
needs "Beal/beal_jet_bounds_lowering.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Reduction of tuples of residues.                                          *)
(* ------------------------------------------------------------------------- *)

(* The reduction of tuples, from the tuples modulo n to the tuples modulo m  *)
(* (m dividing n), coordinate by coordinate                                  *)
let beal_jets_flag_overlap_lower = new_definition
 `beal_jets_flag_overlap_lower (k:K ring) (J:idx->bool) (m:num) (n:num) =
    \(i:I) (x:idx). ixfun J (\j. beal_jets_down k m n i (ixapp J x j))`;;

(* the reduction is additive at every i *)
let BEAL_JETS_FLAG_OVERLAP_LOWER = prove
 (`!(k:K ring) J (m:num) (n:num) (i:I).
        number_field k /\ ~(n = 0) /\ m divides n /\ FINITE J
        ==> group_homomorphism
              (beal_ix_pi_group J
                 (\j. ring_additive_group (beal_stap_mod_ring k n)),
               beal_ix_pi_group J
                 (\j. ring_additive_group (beal_stap_mod_ring k m)))
              (beal_jets_flag_overlap_lower k J m n i)`,
  ASM_SIMP_TAC[beal_jets_flag_overlap_lower; BEAL_JB_OVERLAP_MEET_PI_HOM; BEAL_JETS_DOWN]);;

(* the reduction is surjective (in the form of the hypothesis of the pull    *)
(* laws)                                                                     *)
let BEAL_JETS_FLAG_OVERLAP_SURJ_LOWER = prove
 (`!(u:(I)net) (k:K ring) J (m:num) (n:num).
        number_field k /\ ~(n = 0) /\ m divides n /\ FINITE J
        ==> eventually
             (\i. !y. y IN group_carrier
                             (beal_ix_pi_group J
                                (\j. ring_additive_group
                                       (beal_stap_mod_ring k m)))
                      ==> ?x. x IN group_carrier
                                     (beal_ix_pi_group J
                                        (\j. ring_additive_group
                                               (beal_stap_mod_ring k n))) /\
                              beal_jets_flag_overlap_lower k J m n i x = y)
             u`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
  X_GEN_TAC `i:I` THEN ASM_SIMP_TAC[BEAL_IX_PI_GROUP_COMPONENTS; RING_ADDITIVE_GROUP;
    TR_BASIC_FORALL_IN_IXPI] THEN
  X_GEN_TAC `g:idx->idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?xx:idx->idx.
        !j. j IN J
            ==> xx j IN ring_carrier (beal_stap_mod_ring (k:K ring) n) /\
                beal_jets_reduce k m n (xx j) = (g:idx->idx) j`
  (X_CHOOSE_TAC `xx:idx->idx`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_MESON_TAC[BEAL_JETS_SURJ_REDUCE];
    ALL_TAC] THEN
  EXISTS_TAC `ixfun J (xx:idx->idx)` THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; beal_jets_flag_overlap_lower;
               TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN; beal_jets_down]);;

let BEAL_JETS_FLAG_OVERLAP_LOWER_MOD_O = prove
 (`!(k:K ring) J (m:num) (n:num) (i:I) x.
        number_field k /\ ~(n = 0) /\ m divides n /\ FINITE J /\
        (!j. j IN J ==> x j IN ring_carrier (ring_of_integers k))
        ==> beal_jets_flag_overlap_lower k J m n i
              (ixfun J (\j. beal_stap_mod_map k n (x j))) =
            ixfun J (\j. beal_stap_mod_map k m (x j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_flag_overlap_lower] THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN; BEAL_JETS_DOWN_MOD_O]);;

(* Multiplication of all coordinates by n *)
let beal_jets_flag_overlap_mul_all = new_definition
 `beal_jets_flag_overlap_mul_all (k:complex ring) (s:beal_input) (N:num)
                                 (n:num) =
    \(i:I) (x:idx).
        ixfun (beal_sm_overlap_coords s)
          (\j. beal_jets_mul_by k N (ring_of_num k n) i
                 (ixapp (beal_sm_overlap_coords s) x j))`;;

(* it is additive at every i *)
let BEAL_JETS_FLAG_OVERLAP_MUL_ALL = prove
 (`!k s (N:num) (n:num) (i:I).
        number_field k /\ ~(N = 0)
        ==> group_homomorphism
              (beal_jets_flag_overlap_coord k s N,
               beal_jets_flag_overlap_coord k s N)
              (beal_jets_flag_overlap_mul_all k s N n i)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_jets_flag_overlap_mul_all; beal_jets_flag_overlap_coord] THEN
  MATCH_MP_TAC BEAL_JB_OVERLAP_MEET_PI_HOM THEN
  ASM_SMT_TAC[BEAL_SM_OVERLAP_COORDS_FINITE; BEAL_JETS_MUL_BY; ring_of_integers;
    RING_OF_NUM; RING_OF_NUM_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* Killing the marker.                                                       *)
(* ------------------------------------------------------------------------- *)

(* A second jet of a low profile is killed (any frame; the slot is s) *)
let BEAL_JETS_FLAG_OVERLAP_KILL_JET = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    s (e:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g /\
        beal_jets_strip_low g (&e * beal_jets_threshold p (FST s))
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt)
              (beal_jets_frame_c tt)
              (ring_of_num (beal_jets_prism_ring P) (p EXP (e * 2)))
              (beal_jets_frame_jet L k P b tt si s 2 g) =
            beal_pc_b_probe_bot L si
              (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_FINITE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_C) THEN
  MP_TAC(INST [`2`,`j:num`] (SPEC_ALL BEAL_JETS_FRAME_JET)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(INST [`2`,`j:num`] (SPEC_ALL BEAL_JETS_FRAME_JET_LE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`si:beal_sector`; `g:real->real`] o
    MATCH_MP BEAL_JETS_FRAME_F) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(INST [`FST (s:num#(K->complex))`,`m:num`; `e:num`,`d:num`]
    (SPEC_ALL BEAL_JETS_FRAME_KILL_TEICH_P_POW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(INST [`2`,`j:num`] (SPEC_ALL BEAL_JETS_FRAME_KILL_JET)) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`;
    `s:num#(K->complex)`] BEAL_JETS_PRISM_ETA_DVD_XI) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_JETS_PRISM_XI_DEF th]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_jets_prism_teich (P:beal_prism) (FST (s:num#(K->complex)))
      (ring_of_num (pbeal_cp av) p) IN
    ring_carrier (beal_jets_prism_ring P) /\
    ring_of_num (beal_jets_prism_ring (P:beal_prism)) p IN
    ring_carrier (beal_jets_prism_ring P)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM; BEAL_JETS_PRISM_TEICH];
    ALL_TAC] THEN
  SIMP_TAC[RING_OF_NUM_EXP; RING_POW_MUL; RING_OF_NUM] THEN
  ABBREV_TAC `X = beal_jets_frame_x (tt:beal_frame)` THEN
  ABBREV_TAC `C = beal_jets_frame_c (tt:beal_frame)` THEN
  ABBREV_TAC `rr = beal_jets_prism_ring (P:beal_prism)` THEN
  ABBREV_TAC `a:R = ring_of_num rr p` THEN
  ABBREV_TAC
   `t = beal_jets_prism_teich (P:beal_prism) (FST (s:num#(K->complex)))
          (ring_of_num (pbeal_cp av) p)` THEN
  ABBREV_TAC `h = beal_jets_prism_eta (P:beal_prism) (s:num#(K->complex))` THEN
  ABBREV_TAC
   `Q = beal_jets_frame_jet (L:beal_series) (k:K ring) (P:beal_prism) b
          (tt:beal_frame) si s 2 g` THEN
  ABBREV_TAC `F0 = beal_jets_frame_f (tt:beal_frame) si g` THEN
  (* Q is killed by t^e (BEAL_JETS_COEFF_KILL_DOWN) *)
  SUBGOAL_THEN
   `beal_jets_coeff_star (L:beal_series) si X (C:R->I->idx) (ring_pow rr t e) Q =
    beal_pc_b_probe_bot L si (\i. ring_additive_group (X i))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_COEFF_KILL_DOWN THEN
    MAP_EVERY EXISTS_TAC [`rr:R ring`; `F0:beal_probe`] THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  (* a - t divides a^e - t^e *)
  SUBGOAL_THEN
   `ring_divides (rr:R ring) (ring_sub rr a t)
      (ring_sub rr (ring_pow rr a e) (ring_pow rr t e))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_pow; RING_SUB_REFL; RING_1; RING_DIVIDES_0; RING_SUB;
     RING_DIVIDES_SUB_POW];
    ALL_TAC] THEN
  (* h^2 divides (a^e - t^e)^2 *)
  SUBGOAL_THEN
   `ring_divides (rr:R ring) (ring_pow rr h 2)
      (ring_pow rr (ring_sub rr (ring_pow rr a e) (ring_pow rr t e)) 2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_DIVIDES_POW_POW; RING_DIVIDES_TRANS];
    ALL_TAC] THEN
  (* t^e divides (a^e)^2 - (a^e - t^e)^2 *)
  SUBGOAL_THEN
   `ring_divides (rr:R ring) (ring_pow rr t e)
      (ring_sub rr (ring_pow rr (ring_pow rr a e) 2)
         (ring_pow rr (ring_sub rr (ring_pow rr a e) (ring_pow rr t e)) 2))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_pow (rr:R ring) a e IN ring_carrier rr /\
      ring_pow rr t e IN ring_carrier rr`
    MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SPEC_TAC(`ring_pow (rr:R ring) t e`,`w:R`) THEN
    SPEC_TAC(`ring_pow (rr:R ring) a e`,`u:R`) THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ring_divides; RING_SUB; RING_POW] THEN
    EXISTS_TAC `ring_sub (rr:R ring) (ring_add rr u u) w` THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:R) IN ring_carrier rr` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_divides]; ALL_TAC] THEN
  (* (a^e)^2 may be replaced by (a^e - t^e)^2 (BEAL_JETS_COEFF_STAR_CONGR) *)
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`; `rr:R ring`;
    `C:R->I->idx`; `ring_pow (rr:R ring) (ring_pow rr a e) 2`;
    `ring_pow (rr:R ring)
       (ring_sub rr (ring_pow rr a e) (ring_pow rr t e)) 2`;
    `Q:beal_probe`] BEAL_JETS_COEFF_STAR_CONGR) THEN
  ASM_SMT_TAC[RING_POW; BEAL_JETS_COEFF_KILL_DVD; RING_DIVIDES_IN_CARRIER]);;

(* one probe beal_jets_flag_overlap_want is killed by the multiplication of  *)
(* all coordinates by p^(e*2)                                                *)
let BEAL_JB_OVERLAP_DESCENT_KILL_WANT = prove
 (`!(L:beal_series) k emb s v
    (P:beal_prism_cx)
    b tt si U D (m:num) ta (e:num).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        m <= beal_jets_budget_shifts b /\
        beal_jets_strip_low (beal_jets_strip_rect b D U)
          (&e * beal_jets_threshold (tr_arith_fin_place_res_prime k v) m)
        ==> beal_pc_b_probe_pull L si
              (\i. beal_jets_flag_overlap_coord k s
                     (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))
              (\i. beal_jets_flag_overlap_coord k s
                     (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))
              (beal_jets_flag_overlap_want L k s v P b tt si U D m ta)
              (beal_jets_flag_overlap_mul_all k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
                 (tr_arith_fin_place_res_prime k v EXP (e * 2))) =
            beal_pc_b_probe_bot L si
              (\i. beal_jets_flag_overlap_coord k s
                     (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))`,
  let cx = beal_jb_overlap_meet_cx in
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  BEAL_JB_OVERLAP_MEET_PARTS_TAC
   [`si:beal_sector`; `U:real`; `D:beal_band`; `m:num`;
    `ta:complex->complex`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_GROUPS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FRAME_LIT) THEN
  MP_TAC(ISPECL
   [`k:complex ring`;
    `\i:I. tr_arith_fin_place_res_prime (k:complex ring) v EXP
           beal_jets_budget_n b`] BEAL_STAP_MOD_RING_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (k:complex ring) (tr_arith_fin_place_res_prime k v EXP (e * 2))
    IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_of_integers; RING_OF_NUM; RING_OF_NUM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_prism_of
      (P:beal_prism_cx)
      (ring_of_num k (tr_arith_fin_place_res_prime k v EXP (e * 2))) =
    ring_of_num (beal_jets_prism_ring P)
      (tr_arith_fin_place_res_prime k v EXP (e * 2))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; BEAL_JETS_PRISM_OF; ring_of_integers;
     RING_OF_NUM_SUBRING_GENERATED];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun jt ->
    let c = concl jt in
    if is_comb c && is_const(fst(strip_comb c)) &&
       fst(dest_const(fst(strip_comb c))) = "beal_pc_b_probe" &&
       fst(dest_const(fst(strip_comb(rand c)))) = "beal_jets_frame_jet"
    then LABEL_TAC "jt" jt THEN
         MP_TAC(ISPECL
          [`L:beal_series`; `k:complex ring`;
           `tr_arith_fin_place_res_prime (k:complex ring) v`;
           `(emb:(complex->bool)->complex->real) v`; `P:beal_prism_cx`;
           `b:beal_budget`; cx `tt:beal_frame`; `si:beal_sector`; rand c;
           `ring_of_num (k:complex ring)
              (tr_arith_fin_place_res_prime k v EXP (e * 2))`]
          BEAL_JETS_FRAME_LIT_MUL_BY)
    else failwith "") THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_KILL_JET; BEAL_PC_B_PROBE_PULL_BOT] THEN
  DISCH_THEN(LABEL_TAC "hk") THEN
  REWRITE_TAC[beal_jets_flag_overlap_want] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
        BEAL_PC_B_PROBE_PULL_PULL (lhand w))) THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD; BEAL_JETS_FLAG_OVERLAP_MUL_ALL] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[beal_jets_flag_overlap_lit; beal_jets_flag_overlap_entry;
    beal_jets_flag_overlap_mul_all; TR_BASIC_IXAPP_IXFUN; BEAL_SM_OVERLAP_COORDS_FINITE;
    BEAL_JB_OVERLAP_MEET_COORDS_MEM] THEN
  MP_TAC(REWRITE_RULE[beal_jets_flag_overlap_entry] (ISPECL
   [`k:complex ring`; `s:beal_input`;
    `tr_arith_fin_place_res_prime (k:complex ring) v EXP beal_jets_budget_n b`;
    `beal_spectral_input_slot_ix s ta`] BEAL_JETS_FLAG_OVERLAP_ENTRY)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "he") THEN
  MP_TAC(ISPECL
   [`k:complex ring`;
    `tr_arith_fin_place_res_prime (k:complex ring) v EXP beal_jets_budget_n b`;
    `ring_of_num (k:complex ring)
       (tr_arith_fin_place_res_prime k v EXP (e * 2))`] BEAL_JETS_MUL_BY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hm") THEN
  USE_THEN "he" (fun he -> USE_THEN "hm" (fun hm ->
    LABEL_TAC "g1" (GEN `i:I` (REWRITE_RULE[o_DEF]
      (MATCH_MP GROUP_HOMOMORPHISM_COMPOSE (CONJ he (SPEC `i:I` hm))))))) THEN
  USE_THEN "jt" (fun jt -> USE_THEN "g1" (fun g1 ->
    MP_TAC(BETA_RULE(ISPECL
     [`L:beal_series`; `si:beal_sector`;
      `\i:I. beal_jets_flag_overlap_coord k s
               (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)`;
      `\i:I. ring_additive_group
               (beal_stap_mod_ring (k:complex ring)
                  (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b))`;
      cx `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`;
      rand(concl jt); cx `beal_jets_frame_literal (tt:beal_frame)`;
      mk_abs(`i:I`,rand(snd(dest_forall(concl g1))))]
     BEAL_PC_B_PROBE_PULL_PULL)))) THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "hk" (fun hk ->
    let args = snd(strip_comb(lhand(concl hk))) in
    MP_TAC(REWRITE_RULE[] (BETA_RULE(ISPECL
     [`L:beal_series`; `si:beal_sector`;
      `\i:I. beal_jets_flag_overlap_coord k s
               (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)`;
      el 2 args; el 3 args; el 4 args; el 5 args;
      `\(i:I) (x:idx). ixapp (beal_sm_overlap_coords s) x
                         (ixinl (beal_spectral_input_slot_ix s ta))`]
     BEAL_PC_B_PROBE_PULL_PULL)))) THEN
  ASM_SMT_TAC[BEAL_JETS_FLAG_OVERLAP_COORD; BEAL_PC_B_PROBE_PULL;
    BEAL_PC_B_PROBE_PULL_BOT]);;

let BEAL_JETS_FLAG_OVERLAP_KILL_MARKER = prove
 (`!(L:beal_series) k emb s v
    (P:beal_prism_cx)
    b tt ff si U (e:num).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        &0 <= U /\
        (!D (m:num).
            D IN beal_jets_fold_parts ff /\ m IN beal_jets_fold_shifts ff D
            ==> m <= beal_jets_budget_shifts b) /\
        beal_band_hi (beal_spectral_input_band s) * U <=
        &e * log(&(tr_arith_fin_place_res_prime k v))
        ==> beal_pc_b_probe_pull L si
              (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
              (beal_jets_flag_overlap_marker L k s v P b tt ff si U)
              (beal_jets_flag_overlap_mul_all k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
                 (tr_arith_fin_place_res_prime k v EXP (e * 2))) =
            beal_pc_b_probe_bot L si
              (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))`,
  let embtm = `emb:(complex->bool)->complex->real` in
  (* the typing of the finite sups of the probes want *)
  let typ_tac : tactic =
    REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP THEN
           ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN
           REPEAT STRIP_TAC) THEN
    MATCH_MP_TAC BEAL_JETS_FLAG_OVERLAP_WANT THEN
    EXISTS_TAC embtm THEN ASM_REWRITE_TAC[] in
  (* the pull of one finite sup (BEAL_PC_B_PROBE_PULL_FINSET_SUP) *)
  let pfs_tac v : tactic =
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
        BEAL_PC_B_PROBE_PULL_FINSET_SUP (lhand w))) THEN
    ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN typ_tac; DISCH_THEN SUBST1_TAC] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
        BEAL_PC_B_PROBE_FSUP_LE w)) THEN
    ASM_SIMP_TAC[BEAL_PC_B_PROBE_BOT; BEAL_JETS_FLAG_OVERLAP_COORD] THEN
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC v THEN DISCH_TAC THEN
    REWRITE_TAC[] in
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_SHIFTS) THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `s:beal_input`;
    `tr_arith_fin_place_res_prime (k:complex ring) v EXP beal_jets_budget_n b`;
    `tr_arith_fin_place_res_prime (k:complex ring) v EXP (e * 2)`]
   BEAL_JETS_FLAG_OVERLAP_MUL_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* below the bottom probe (BEAL_PC_B_PROBE_LE_BOT) *)
  W(fun (asl,w) -> MP_TAC(ISPECL
     [`L:beal_series`; `si:beal_sector`;
      `\i:I. beal_jets_flag_overlap_coord k s
               (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)`;
      lhand w] BEAL_PC_B_PROBE_LE_BOT)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_B_PROBE_PULL; BEAL_JETS_FLAG_OVERLAP_COORD;
     BEAL_JETS_FLAG_OVERLAP_MARKER];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[beal_jets_flag_overlap_marker] THEN
  pfs_tac `D:beal_band` THEN pfs_tac `m:num` THEN
  pfs_tac `ta:complex->complex` THEN
  (* the rectangle beal_jets_strip_rect b D U is low *)
  SUBGOAL_THEN
   `beal_jets_strip_low (beal_jets_strip_rect b D U)
      (&e * beal_jets_threshold (tr_arith_fin_place_res_prime (k:complex ring) v) m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_STRIP_LOW_MONO THEN
    EXISTS_TAC `beal_band_hi D * U` THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_STRIP_ON_LOW THEN EXISTS_TAC `b:beal_budget` THEN
      ASM_SMT_TAC[BEAL_JETS_STRIP_LE_RECT; BEAL_JETS_STRIP_RECT; BEAL_JETS_STRIP_LE_REFL];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`tr_arith_fin_place_res_prime (k:complex ring) v`;
      `beal_spectral_input_band s`; `ff:beal_fold`; `D:beal_band`; `m:num`]
     BEAL_JETS_FOLD_TILE_LE) THEN
    ASM_REWRITE_TAC[BEAL_BAND_LE_IFF; beal_jets_tile; beal_jets_factor;
                    beal_jets_threshold] THEN
    SUBGOAL_THEN
     `&0 < &(tr_arith_fin_place_res_prime (k:complex ring) v) pow m`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_POW_LT; PRIME_IMP_NZ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_BAND_SCALE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `a * b / c = (a * b) / c`; REAL_LE_RDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `beal_band_hi (beal_spectral_input_band s) * U` THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(a * u) * c = (c * a) * u`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_JB_OVERLAP_DESCENT_KILL_WANT; BEAL_PC_PROBE_LE_REFL]);;

(* Descent to a precision fixed from U *)
let BEAL_JETS_FLAG_OVERLAP_DESCEND = prove
 (`!(L:beal_series) k emb s v
    (P:beal_prism_cx)
    b tt ff si A U (e:num).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) (beal_spectral_input_band s) ff /\
        &0 <= U /\
        (!D (m:num).
            D IN beal_jets_fold_parts ff /\ m IN beal_jets_fold_shifts ff D
            ==> m <= beal_jets_budget_shifts b) /\
        beal_band_hi (beal_spectral_input_band s) * U <=
        &e * log(&(tr_arith_fin_place_res_prime k v)) /\
        (tr_arith_fin_place_res_prime k v EXP (e * 2)) divides
        (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
        ==> ?Q. beal_pc_b_probe L si
                  (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP (e * 2)))) Q /\
                beal_pc_b_probe_pull L si
                  (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)))
                  (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP (e * 2))))
                  Q
                  (beal_jets_flag_overlap_lower k (beal_sm_overlap_coords s)
                     (tr_arith_fin_place_res_prime k v EXP (e * 2))
                     (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)) =
                beal_jets_flag_overlap_meet L k s v P b tt ff si A U /\
                beal_pc_b_probe_ceil L si
                  (\i. (beal_jets_flag_overlap_coord k s
                 (tr_arith_fin_place_res_prime k v EXP (e * 2)))) Q U`,
  BEAL_JB_OVERLAP_MEET_SETUP_TAC THEN
  SUBGOAL_THEN
   `~(tr_arith_fin_place_res_prime (k:complex ring) v EXP (e * 2) = 0)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FLAG_OVERLAP_MARKER) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FLAG_OVERLAP_MEET) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FLAG_OVERLAP_MARKER_CEIL) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_FLAG_OVERLAP_KILL_MARKER) THEN
  MP_TAC(beal_jb_overlap_meet_at_budget BEAL_JETS_FLAG_OVERLAP_TAPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "tp") THEN DISCH_THEN(LABEL_TAC "km") THEN
  DISCH_THEN(LABEL_TAC "mc") THEN DISCH_THEN(LABEL_TAC "mt") THEN
  DISCH_THEN(LABEL_TAC "mk") THEN
  SUBGOAL_THEN
   `beal_pc_probe_le
      (beal_jets_flag_overlap_meet (L:beal_series) k s v
         (P:beal_prism_cx)
         b tt ff si A U)
      (beal_jets_flag_overlap_marker L k s v P b tt ff si U)`
  (LABEL_TAC "le") THENL
   [ASM_SMT_TAC[beal_jets_flag_overlap_meet; BEAL_PC_PROBE_INF_LE_LEFT;
      BEAL_PC_B_PROBE_RAW];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_EXISTS_DESCEND THEN
  EXISTS_TAC
   `beal_jets_flag_overlap_mul_all k s
      (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
      (tr_arith_fin_place_res_prime k v EXP (e * 2)):I->idx->idx` THEN
  ASM_SIMP_TAC[BEAL_JETS_FLAG_OVERLAP_COORD; BEAL_JETS_FLAG_OVERLAP_MUL_ALL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_B_PROBE_CEIL_OF_LE];
    ASM_SMT_TAC[beal_jets_flag_overlap_coord; BEAL_JETS_FLAG_OVERLAP_LOWER;
      BEAL_SM_OVERLAP_COORDS_FINITE];
    ASM_SIMP_TAC[beal_jets_flag_overlap_coord; BEAL_JETS_FLAG_OVERLAP_SURJ_LOWER;
      BEAL_SM_OVERLAP_COORDS_FINITE];
    (* below the bottom probe: BEAL_PC_B_PROBE_PULL_MONO, the killed marker *)
    ASM_SMT_TAC[BEAL_PC_B_PROBE_LE_BOT; BEAL_PC_B_PROBE_PULL; BEAL_JETS_FLAG_OVERLAP_COORD;
      BEAL_JETS_FLAG_OVERLAP_MUL_ALL; BEAL_PC_B_PROBE_PULL_MONO];
    (* the kernel of the reduction (BEAL_JETS_DOWN_KER) *)
    REPEAT GEN_TAC THEN
      SIMP_TAC[beal_jets_flag_overlap_coord; beal_jets_flag_overlap_lower;
        beal_jets_flag_overlap_mul_all; BEAL_IX_PI_GROUP_COMPONENTS;
        BEAL_SM_OVERLAP_COORDS_FINITE; RING_ADDITIVE_GROUP; TR_BASIC_IXFUN_EQ] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `?zz:idx->idx.
          !j. j IN beal_sm_overlap_coords s
              ==> zz j IN
                  ring_carrier
                   (beal_stap_mod_ring (k:complex ring)
                      (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)) /\
                  beal_jets_mul_by k
                    (tr_arith_fin_place_res_prime k v EXP beal_jets_budget_n b)
                    (ring_of_num k (tr_arith_fin_place_res_prime k v EXP (e * 2)))
                    (i:I) (zz j) =
                  ixapp (beal_sm_overlap_coords s) x j`
      (X_CHOOSE_TAC `zz:idx->idx`) THENL
       [ASM_SIMP_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM; BEAL_JETS_DOWN_KER;
          TR_BASIC_IXAPP_IN_IXPI; BEAL_SM_OVERLAP_COORDS_FINITE];
        ALL_TAC] THEN
      EXISTS_TAC `ixfun (beal_sm_overlap_coords s) (zz:idx->idx)` THEN
      ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; BEAL_SM_OVERLAP_COORDS_FINITE;
        TR_BASIC_IXFUN_IXAPP; TR_BASIC_IXFUN_EQ]]);;

type_invention_error := false;;
