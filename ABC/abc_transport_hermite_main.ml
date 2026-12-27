(* ========================================================================= *)
(* Constructing the Hermite move: the integral Hermite matrix                *)
(* (ABC/abc_transport_hermite_matrix.ml and                                  *)
(* ABC/abc_transport_hermite_height.ml) with the leakage bound of            *)
(* ABC/abc_transport_hermite_leakage.ml, applied to the lines of strong      *)
(* packets, proves the statement of ABC/abc_transport_hermite_spec.ml        *)
(* (ABC_TRANSPORT_HERMITE_ESTABLISHED). The node count is chosen from the    *)
(* aperture budget alone; only the multiplicity grows with q.                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The numerical conditions are the predicate                              *)
(*   abc_transport_hermite_fits s a sg q m nu (a conjunction of five         *)
(*   conditions). sigma is written sg.                                       *)
(* - ABC_TRANSPORT_HERMITE_FITS_GOOD: that the packet system P is strong is  *)
(*   abc_decoder_packet_sys_strong s P a q; the lists are indexed by         *)
(*   abc_transport_hermite_slot m nu; the matrix is                          *)
(*   abc_transport_hermite_matrix integer_ring m nu t.                       *)
(* - ABC_TRANSPORT_HERMITE_ESTABLISHED is the statement described in the     *)
(*   header of ABC/abc_transport_hermite_spec.ml (no constant names it).     *)
(*   ABC_TRANSPORT_HERMITE_LEAKAGE is an internal lemma.                     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_group.ml";;
needs "ABC/abc_transport_hermite_height.ml";;
needs "ABC/abc_transport_hermite_leakage.ml";;
needs "ABC/abc_transport_hermite_matrix.ml";;
needs "ABC/abc_transport_hermite_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The numerical conditions needed for applying the leakage bound.           *)
(* ------------------------------------------------------------------------- *)

let abc_transport_hermite_fits = new_definition
 `abc_transport_hermite_fits (s:num) (a:real) (sg:real) (q:num) (m:num)
                             (nu:num) <=>
        &0 < sg /\
        sg <= a / (&2 * &s pow 3) /\
        &s pow 3 <= sg * &q /\
        &nu <= sg * &q /\
        (&4 * &s pow 2) * &q <= (((&2 * &s pow 3) * sg) / a) * (&m * &nu)`;;

let ABC_TRANSPORT_HERMITE_CEIL = prove
 (`!x. &0 <= x
       ==> x <= &(minimal n. x <= &n) /\ &(minimal n. x <= &n) < x + &1`,
  ASM_SMT_TAC[MINIMAL; REAL_ARCH_SIMPLE; REAL_OF_NUM_SUB; LE_1]);;

let ABC_TRANSPORT_HERMITE_FLOOR = prove
 (`!x. &0 <= x
       ==> &(minimal n. x < &(n + 1)) <= x /\
           x < &((minimal n. x < &(n + 1)) + 1)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\n:num. x < &(n + 1)` MINIMAL) THEN
  MP_TAC(SPEC `x:real` REAL_ARCH_SIMPLE) THEN ASM_SMT_TAC[SUB_ADD]);;

let ABC_TRANSPORT_HERMITE_CHOOSE_PARAMETERS = prove
 (`!s a sg q.
        2 <= s /\ &0 < a /\ a <= &1 / &4 /\ &0 < sg /\
        sg <= a / (&2 * &s pow 3) /\ &s pow 3 <= sg * &q
        ==> ?m nu. 0 < m /\ 0 < nu /\
                   &m <= (&12 * &s pow 2) / sg pow 2 /\
                   abc_transport_hermite_fits s a sg q m nu`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= &s` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&4 <= &s pow 2 /\ &8 <= &s pow 3` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `(&2:real) pow 2`;
      TRANS_TAC REAL_LE_TRANS `(&2:real) pow 3`] THEN
    (CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC]) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sg pow 2 /\ sg pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT; REAL_POW_1_LE; REAL_LE_TRANS; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  MP_TAC(SPEC `&2 / sg pow 2` ABC_TRANSPORT_HERMITE_CEIL) THEN
  MP_TAC(SPEC `sg * &q` ABC_TRANSPORT_HERMITE_FLOOR) THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POS; REAL_LE_MUL] THEN
  SPEC_TAC(`minimal n. sg * &q < &(n + 1)`,`nu:num`) THEN
  SPEC_TAC(`minimal n. &2 / sg pow 2 <= &n`,`m:num`) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `nu:num`] THEN
  ASM_REWRITE_TAC[abc_transport_hermite_fits] THEN
  SUBGOAL_THEN `&0 < &2 / sg pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN
    SUBGOAL_THEN `&1 <= inv(sg pow 2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&48 * inv(sg pow 2) <= (&12 * &s pow 2) * inv(sg pow 2)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[real_div]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&2 * &s pow 3) * &q` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_POS] THEN
    SUBGOAL_THEN `&2 * &s pow 3 = (&2 * &s) * &s pow 2` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `((&2 * &s pow 3) * &q) / a` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(((&2 * &s pow 3) * sg) / a) * (&q / sg)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < sg` THEN UNDISCH_TAC `&0 < a` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&2 / sg pow 2) * (sg * &q / &2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < sg` THEN
    CONV_TAC REAL_FIELD;
    ASM_SMT_TAC[REAL_LE_MUL2]]);;

(* ------------------------------------------------------------------------- *)
(* Good transport at all shifts, with the transport matrix specified.        *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_HERMITE_LOW_RANK_MONO = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) rk rk' (a:K->L->A).
        tr_matrix_approx_low_rank r s t rk a /\ rk <= rk'
        ==> tr_matrix_approx_low_rank r s t rk' a`,
  REWRITE_TAC[tr_matrix_approx_low_rank] THEN SMT_TAC[]);;

let ABC_TRANSPORT_HERMITE_SIMPLE_IN = prove
 (`!s i z. i < s
           ==> abc_decoder_simple integer_ring s i z IN
               group_carrier(abc_decoder_g s integer_ring)`,
  SIMP_TAC[ABC_DECODER_SIMPLE_IN; INTEGER_RING; IN_UNIV]);;

let ABC_TRANSPORT_HERMITE_LEAKAGE = prove
 (`!s a sg q m nu p P i k t.
        abc_transport_hermite_fits s a sg q m nu /\
        abc_decoder_packet_strong s p P a q /\ m <= p /\ i < s /\
        k IN group_carrier(abc_decoder_g s integer_ring)
        ==> abc_transport_leaks p P (abc_transport_hermite_slot m nu)
              (\j. group_mul (abc_decoder_g s integer_ring) k
                     (abc_decoder_simple integer_ring s i (&(FST j))))
              (\j. group_mul (abc_decoder_g s integer_ring) k
                     (abc_decoder_simple integer_ring s i (t + &(FST j))))
              (abc_transport_hermite_matrix integer_ring m nu t)
              (((&10 * &s pow 3) * sg) / a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [abc_transport_hermite_fits]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "sg" o last o CONJUNCTS) o
    GEN_REWRITE_RULE I [abc_decoder_packet_strong]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_decoder_packet]) THEN
  SUBGOAL_THEN `field (integer_mod_ring p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  REMOVE_THEN "sg" (MP_TAC o SPEC `sg:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bs:(num->num->int)->(idx->int)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w"))))) THEN
  REMOVE_THEN "w" (MP_TAC o SPECL [`k:num->num->int`; `i:num`; `&0:int`]) THEN
  ASM_SIMP_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:idx->idx->(1->num)->int` (LABEL_TAC "W")) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`;
     `abc_decoder_packet_v
       (P:(idx->bool)#(idx->bool)#(idx->idx->int)#
          ((num->num->int)->idx->idx->int))`;
    `abc_decoder_packet_b
      (P:(idx->bool)#(idx->bool)#(idx->idx->int)#
          ((num->num->int)->idx->idx->int))`;
    `nu:num`; `4 * s EXP 2 * q`; `&4 * &s pow 3 * sg / a`;
    `\z. abc_decoder_packet_f
      (P:(idx->bool)#(idx->bool)#(idx->idx->int)#
          ((num->num->int)->idx->idx->int))
           (group_mul (abc_decoder_g s integer_ring) k
              (abc_decoder_simple integer_ring s i z))`;
    `abc_decoder_packet_pi
      (P:(idx->bool)#(idx->bool)#(idx->idx->int)#
          ((num->num->int)->idx->idx->int))`;
    `\z. (Bs:(num->num->int)->(idx->int)->bool)
           (group_mul (abc_decoder_g s integer_ring) k
              (abc_decoder_simple integer_ring s i z))`;
    `W:idx->idx->(1->num)->int`; `m:num`; `t:int`]
   ABC_TRANSPORT_HERMITE_LINE_RANK_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[abc_transport_hermite_line; GROUP_MUL;
      ABC_TRANSPORT_HERMITE_SIMPLE_IN] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; POLY_EVAL_AT_0];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      REMOVE_THEN "W" (MP_TAC o SPEC `b:idx`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`z:int`; `h:num`] o
        CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      REWRITE_TAC[COEFF] THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[INTEGER_MOD_RING_OF_NUM; INT_REM_LT]];
    ALL_TAC] THEN
  REWRITE_TAC[abc_transport_leaks] THEN
  SUBGOAL_THEN
   `abc_transport_red p (abc_transport_hermite_matrix integer_ring m nu t) =
    abc_transport_hermite_matrix (integer_mod_ring p) m nu
      (ring_of_int (integer_mod_ring p) t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; abc_transport_red] THEN
    ASM_SMT_TAC[INTEGER_MOD_RING_OF_INT; ABC_TRANSPORT_HERMITE_MATRIX_MAP;
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    ABC_TRANSPORT_HERMITE_LOW_RANK_MONO)) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[REAL_POS; abc_transport_hermite_slot;
    CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  ASM_SMT_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_POW]);;

let ABC_TRANSPORT_HERMITE_FITS_GOOD = prove
 (`!s a sg q m nu P i g t.
        abc_transport_hermite_fits s a sg q m nu /\
        abc_decoder_packet_sys_strong s P a q /\
        i < s /\ g IN group_carrier(abc_decoder_g s integer_ring)
        ==> abc_transport_good (abc_decoder_g s integer_ring) P
              (abc_transport_hermite_slot m nu)
              (\j. group_mul (abc_decoder_g s integer_ring) g
                     (abc_decoder_simple integer_ring s i (&(FST j))))
              (\j. group_mul (abc_decoder_g s integer_ring) g
                     (abc_decoder_simple integer_ring s i (t + &(FST j))))
              (abc_transport_hermite_matrix integer_ring m nu t)
              (((&10 * &m) * &nu) * log((&2 + &m) + abs(real_of_int t)))
              (((&10 * &s pow 3) * sg) / a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_transport_good;
    ABC_TRANSPORT_HERMITE_DET_NE_ZERO_INT; abc_transport_row_cost;
    ABC_TRANSPORT_HERMITE_MATRIX_HEIGHT] THEN
  EXISTS_TAC `m:num` THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  X_GEN_TAC `k:num->num->int` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; ABC_TRANSPORT_HERMITE_SIMPLE_IN] THEN
  MATCH_MP_TAC ABC_TRANSPORT_HERMITE_LEAKAGE THEN
  EXISTS_TAC `q:num` THEN ASM_SMT_TAC[GROUP_MUL;
    abc_decoder_packet_sys_strong]);;

let ABC_TRANSPORT_HERMITE_ESTABLISHED = prove
 (`!s a sg.
      2 <= s /\ &0 < a /\ a <= &1 / &4 /\ &0 < sg /\
      sg <= a / (&2 * &s pow 3)
      ==> ?N. !q. N <= q
              ==> !P. abc_decoder_packet_sys_strong s P a q
                      ==> ?m nu.
                            0 < m /\ 0 < nu /\
                            &m <= (&12 * &s pow 2) / sg pow 2 /\
                            &nu <= sg * &q /\
                            !i g t.
                              i < s /\
                              g IN group_carrier(abc_decoder_g s integer_ring)
                              ==> abc_transport_ride
                                    (abc_decoder_g s integer_ring) P
                                    ({u | u < m} CROSS {v | v < nu})
                                    (\j. group_mul
                                           (abc_decoder_g s integer_ring) g
                                           (abc_decoder_simple integer_ring s
                                              i (&(FST j))))
                                    (\j. group_mul
                                           (abc_decoder_g s integer_ring) g
                                           (abc_decoder_simple integer_ring s
                                              i (t + &(FST j))))
                                    (((&10 * &m) * &nu) *
                                     log((&2 + &m) + abs(real_of_int t)))
                                    (((&10 * &s pow 3) * sg) / a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `&s pow 3 / sg` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  X_GEN_TAC `P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
                     ((num->num->int)->idx->idx->int)` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_HERMITE_CHOOSE_PARAMETERS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `nu:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[abc_transport_hermite_fits]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REWRITE_TAC[abc_transport_ride; abc_transport_trip] THEN CONJ_TAC THENL
   [EXISTS_TAC `abc_transport_hermite_matrix integer_ring m nu t` THEN
    REWRITE_TAC[GSYM abc_transport_hermite_slot] THEN
    ASM_MESON_TAC[ABC_TRANSPORT_HERMITE_FITS_GOOD];
    ALL_TAC] THEN
  EXISTS_TAC `abc_transport_hermite_matrix integer_ring m nu (--t)` THEN
  REWRITE_TAC[GSYM abc_transport_hermite_slot] THEN
  MP_TAC(SPECL
   [`group_mul (abc_decoder_g s integer_ring) g
       (abc_decoder_simple integer_ring s i t)`; `--t:int`]
   (GENL [`g:num->num->int`; `t:int`]
     (SPEC_ALL ABC_TRANSPORT_HERMITE_FITS_GOOD))) THEN
  ASM_SIMP_TAC[GROUP_MUL; ABC_TRANSPORT_HERMITE_SIMPLE_IN; int_neg_th;
    REAL_ABS_NEG] THEN
  MATCH_MP_TAC(TAUT `a = b ==> a ==> b`) THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN BINOP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:num#num` THEN
  BETA_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; ABC_TRANSPORT_HERMITE_SIMPLE_IN] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `s:num`; `i:num`]
    ABC_DECODER_SIMPLE_ADD) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  ASM_SMT_TAC[]);;
