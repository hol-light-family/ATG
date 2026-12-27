(* ========================================================================= *)
(* From the plan to decoding identities: the sizes of the packets and the    *)
(* applicability of the robust decoder at any q with                         *)
(* gamma n q <= T <= 2 gamma n q (abc_assembly_fits).                        *)
(* ABC_ASSEMBLY_MASKED_DECODE: for a fixed input matrix with the sign        *)
(* moments, at every large prime, any family of probes with certificates is  *)
(* decoded, for any masks. ABC_ASSEMBLY_PACKET_ASPECT,                       *)
(* ABC_ASSEMBLY_PACKET_SIZE: the ambient dimension of a strong packet is     *)
(* controlled by the packet dimension, and is polynomial in p.               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Scales, plans and abc_assembly_fits as in ABC/abc_assembly_plan.ml; T   *)
(*   is written TT.                                                          *)
(* - ABC_ASSEMBLY_DECODE_DEGREE and ABC_ASSEMBLY_DECODE_RADIUS bound the     *)
(*   degree and the jet radius of the certificates.                          *)
(* - Packets and packet systems over the group abc_decoder_g s integer_ring  *)
(*   as in ABC/abc_decoder_packet.ml; that a packet is strong is             *)
(*   abc_decoder_packet_strong s p P a q (it contains the validity of the    *)
(*   packet at the prime p), and for a packet system it is                   *)
(*   abc_decoder_packet_sys_strong; that s is not zero is ~(s = 0). The logs *)
(*   of cardinals of the (nonempty) coordinate sets are plain log, as in the *)
(*   condition aspect of abc_cost_data_residue (ABC/abc_cost_data.ml).       *)
(* - ABC_ASSEMBLY_MASKED_DECODE: X, M, L, Alt, R, C are type variables; the  *)
(*   axis is a FINITE set xs:X->bool and the masks a set ms:M->bool with     *)
(*   mask m in the group abc_decoder_g s integer_ring; the label,            *)
(*   alternative, row and column sets are quantified inside, rows FINITE.    *)
(*   The polar statement is not a hypothesis: the proof cites the theorem    *)
(*   ABC_POLAR_POLAR of ABC/abc_polar.ml at the universes of num and X (rows *)
(*   {j | j < abc_scale_n sc}, columns xs), so this file also needs that     *)
(*   file. Robustness is abc_decoder_packet_robust at the universes of the   *)
(*   types X, L, Alt, R, C. As in ABC/abc_decoder_spec.ml, robustness is     *)
(*   assumed at the odd primes only; the conclusion is for large primes. The *)
(*   sum over x of A j x times z i x is the isum over xs.                    *)
(* - Eventually for primes p is written ?N. !p. N <= p /\ prime p ==> ...    *)
(* - Lemmas: ABC_ASSEMBLY_DECODE_HAS_DECODE_MASK (decoding with group masks  *)
(*   gives decoding with masks drawn from any set mapped into the group)     *)
(*   and ABC_ASSEMBLY_DECODE_SIZE_ARITH (arithmetic).                        *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_assembly_estimates.ml";;
needs "ABC/abc_decoder_spec.ml";;
needs "ABC/abc_polar.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Degree and jet radius of the certificates.                                *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_DECODE_DEGREE = prove
 (`!(sc:real#num) (TT:num) (q:num).
        abc_scale sc /\ abc_assembly_fits sc TT q
        ==> abc_scale_cstar sc * &TT <= (&(abc_scale_n sc) * &q) / &10000`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_assembly_fits] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_SCALE_S_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_S_GE) THEN
  TRANS_TAC REAL_LE_TRANS
   `abc_scale_cstar sc *
    (&2 * abc_scale_gamma sc * &(abc_scale_n sc) * &q)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; ABC_SCALE_CSTAR_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_scale_cstar sc * (&2 * abc_scale_gamma sc * &(abc_scale_n sc) * &q) =
    (&2 / abc_scale_s sc) * (&(abc_scale_n sc) * &q)`
  SUBST1_TAC THENL
   [REWRITE_TAC[abc_scale_cstar; abc_scale_gamma] THEN
    UNDISCH_TAC `&0 < abc_scale_s sc` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `x / &10000 = inv(&10000) * x`] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_LDIV_EQ]);;

let ABC_ASSEMBLY_DECODE_RADIUS = prove
 (`!(sc:real#num) (s:num) (TT:num) (q:num).
        abc_scale sc /\ &s <= abc_scale_s sc /\ abc_assembly_fits sc TT q
        ==> ((abc_scale_a sc + abc_scale_beta sc * (&4 * &s pow 2)) *
             &(abc_scale_n sc)) * &q <= abc_scale_rho sc * &TT`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_assembly_fits] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_SCALE_S_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_S_GE) THEN
  SUBGOAL_THEN
   `abc_scale_a sc + abc_scale_beta sc * (&4 * &s pow 2) <=
    abc_scale_rho sc * abc_scale_gamma sc`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `abc_scale_a sc + abc_scale_beta sc * (&4 * abc_scale_s sc pow 2)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LADD; REAL_LE_LMUL; ABC_SCALE_BETA_POS; REAL_POW_LE2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `abc_scale_a sc + abc_scale_beta sc * (&4 * abc_scale_s sc pow 2) =
      (abc_scale_s sc + &4) / abc_scale_s sc pow 8 /\
      abc_scale_rho sc * abc_scale_gamma sc =
      abc_scale_s sc pow 2 / abc_scale_s sc pow 8`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[abc_scale_a; abc_scale_beta; abc_scale_rho;
                  abc_scale_gamma] THEN
      CONJ_TAC THEN UNDISCH_TAC `&0 < abc_scale_s sc` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_POW_LT] THEN
    SUBGOAL_THEN
     `&10000000000 * abc_scale_s sc <= abc_scale_s sc pow 2`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `((abc_scale_rho sc * abc_scale_gamma sc) * &(abc_scale_n sc)) * &q` THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL; ABC_SCALE_RHO_POS]);;

(* ------------------------------------------------------------------------- *)
(* Decoding at every large prime, for any masks.                             *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_DECODE_HAS_DECODE_MASK = prove
 (`!(r:A ring) n (rs:R->bool) (ds:D->bool) (bs:B->bool) (vs:V->bool)
    (ls:L->bool) (alts:Alt->bool) (ms:M->bool) (gs:G->bool) beta
    (S:L->Alt->R->D->A) first proj (FF:L->num->G->V->B->A) (mask:M->G).
        (!m. m IN ms ==> mask m IN gs) /\
        abc_decoder_has_decode r n rs ds bs vs ls alts gs beta S first proj FF
        ==> abc_decoder_has_decode r n rs ds bs vs ls alts ms beta S first proj
              (\i j m. FF i j (mask m))`,
  ASM_SIMP_TAC[abc_decoder_has_decode]);;

let ABC_ASSEMBLY_MASKED_DECODE = prove
 (`!(sc:real#num) (s:num) (TT:num) (q:num) (xs:X->bool) (A:num->X->int)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int))
    (ms:M->bool) (mask:M->num->num->int).
        abc_scale sc /\ ~(s = 0) /\ &s <= abc_scale_s sc /\
        abc_assembly_fits sc TT q /\
        FINITE xs /\ abc_polar_moments {j | j < abc_scale_n sc} xs A /\
        (!p. prime p /\ ~(p = 2)
             ==> abc_decoder_packet_robust (:X) (:L) (:Alt) (:R) (:C) s p
                   (P p) (abc_scale_a sc) q) /\
        (!m. m IN ms ==> mask m IN group_carrier(abc_decoder_g s integer_ring))
        ==> ?N. !p. N <= p /\ prime p
              ==> !(labs:L->bool) (alts:Alt->bool) (rows:R->bool)
                   (cols:C->bool) (z:L->X->int) (S:L->Alt->R->C->int)
                   (first:Alt).
                    FINITE rows /\
                    (!target.
                       target IN labs
                       ==> abc_has_cert (integer_mod_ring p) p s xs labs alts
                             rows cols
                             (\i x. ring_of_int
                                      (abc_witt_w p s (integer_mod_ring p))
                                      (z i x))
                             S first target
                             (abc_scale_cstar sc * &TT * &p pow (s - 1))
                             (abc_scale_rho sc * &TT * &p pow (s - 1)))
                    ==> abc_decoder_has_decode (integer_mod_ring p)
                          (abc_scale_n sc) rows cols
                          (abc_decoder_packet_b (P p))
                          (abc_decoder_packet_v (P p)) labs alts ms
                          (abc_scale_beta sc) S first
                          (abc_decoder_packet_pi (P p))
                          (\i j m. abc_decoder_packet_f (P p)
                                     (group_mul (abc_decoder_g s integer_ring)
                                        (mask m)
                                        (abc_decoder_central integer_ring s
                                           (isum xs (\x. A j x * z i x)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(:num)`; `(:X)`; `{j:num | j < abc_scale_n sc}`; `xs:X->bool`;
    `A:num->X->int`; `s:num`; `q:num`] ABC_POLAR_POLAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET_UNIV; GSYM MEMBER_NOT_EMPTY;
      IN_ELIM_THM] THEN
    ASM_SMT_TAC[ABC_SCALE_N_POS; abc_assembly_fits];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "polar")) THEN
  EXISTS_TAC `MAX N 3` THEN X_GEN_TAC `p:num` THEN
  REWRITE_TAC[ARITH_RULE `MAX N 3 <= p <=> N <= p /\ 3 <= p`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`labs:L->bool`; `alts:Alt->bool`; `rws:R->bool`; `cols:C->bool`;
    `z:L->X->int`; `S:L->Alt->R->C->int`; `first:Alt`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "polar" (MP_TAC o SPEC `p:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `Tr:((X#num->num)->int)->((num#num->num)->int)`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o GEN_REWRITE_RULE
    (BINDER_CONV o RAND_CONV) [abc_decoder_packet_robust]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`abc_scale_n sc`; `xs:X->bool`; `labs:L->bool`; `alts:Alt->bool`;
    `rws:R->bool`; `cols:C->bool`; `A:num->X->int`; `z:L->X->int`;
    `S:L->Alt->R->C->int`; `first:Alt`;
    `(&(CARD {j:num | j < abc_scale_n sc}) * &q * &p pow (s - 1)) / &10000`;
    `abc_scale_cstar sc * &TT * &p pow (s - 1)`;
    `abc_scale_rho sc * &TT * &p pow (s - 1)`;
    `abc_scale_beta sc`;
    `Tr:((X#num->num)->int)->((num#num->num)->int)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_UNIV; CARD_NUMSEG_LT] THEN
    SUBGOAL_THEN `&0 <= &p pow (s - 1)` ASSUME_TAC THENL
     [SIMP_TAC[REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_MUL; REAL_POS];
      ASM_SMT_TAC[REAL_LE_RMUL; ABC_ASSEMBLY_DECODE_DEGREE];
      ASM_SIMP_TAC[ABC_SCALE_BETA_POS; REAL_LT_IMP_LE];
      MATCH_MP_TAC(REAL_ARITH
       `((a * n) * q) * x <= (r * t) * x
        ==> a * n * q * x <= r * t * x`) THEN
      ASM_SIMP_TAC[REAL_LE_RMUL; ABC_ASSEMBLY_DECODE_RADIUS]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o
    ISPECL [`ms:M->bool`; `mask:M->num->num->int`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
      ABC_ASSEMBLY_DECODE_HAS_DECODE_MASK)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sizes of the packets.                                                     *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_PACKET_ASPECT = prove
 (`!(sc:real#num) (s:num) (p:num) (q:num)
    (P:(idx->bool)#(idx->bool)#(idx->idx->int)#
       ((num->num->int)->idx->idx->int)).
        abc_scale sc /\ ~(s = 0) /\ &s <= abc_scale_s sc /\
        abc_decoder_packet_strong s p P (abc_scale_a sc) q
        ==> log(&(CARD(abc_decoder_packet_v P))) <=
            abc_scale_s sc pow 5 + log(&(CARD(abc_decoder_packet_b P)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_decoder_packet_strong; abc_decoder_packet] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_SCALE_S_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_S_GE) THEN
  SUBGOAL_THEN
   `&8 * &s pow 2 / abc_scale_a sc = &8 * &s pow 2 * abc_scale_s sc pow 7`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[abc_scale_a] THEN
    UNDISCH_TAC `&0 < abc_scale_s sc` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &8 * &s pow 2 * abc_scale_s sc pow 7` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `&s pow 2`; `&1`; `abc_scale_s sc pow 7`]
      REAL_LE_MUL2) THEN
    ASM_SMT_TAC[REAL_POW_LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log(&8 * &s pow 2 * abc_scale_s sc pow 7) <= abc_scale_s sc pow 2`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(abc_scale_s sc pow 10)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS
       `&8 * abc_scale_s sc pow 2 * abc_scale_s sc pow 7` THEN
      ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE; REAL_POW_LE2; REAL_POW_ADD;
        ABC_SCALE_MUL_POWER_LE];
      ASM_SIMP_TAC[LOG_POW] THEN MP_TAC(SPEC `abc_scale_s sc` LOG_LT_X) THEN
      MP_TAC(SPECL [`&10`; `abc_scale_s sc`; `abc_scale_s sc`]
        REAL_LE_RMUL) THEN
      ASM_REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `log((&8 * &s pow 2 * abc_scale_s sc pow 7) pow (s EXP 3) *
        &(CARD(abc_decoder_packet_b
                (P:(idx->bool)#(idx->bool)#(idx->idx->int)#
                   ((num->num->int)->idx->idx->int)))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LOG_MONO_LE_IMP; REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL; REAL_POW_LT; REAL_ARITH `&1 <= c ==> &0 < c`; LOG_POW;
    REAL_OF_NUM_LT; LT_NZ; CARD_EQ_0; REAL_LE_RADD; GSYM REAL_OF_NUM_POW] THEN
  TRANS_TAC REAL_LE_TRANS `abc_scale_s sc pow 3 * abc_scale_s sc pow 2` THEN
  ASM_SMT_TAC[REAL_LE_MUL2; REAL_POW_LE; LOG_POS; REAL_POW_LE2]);;

let ABC_ASSEMBLY_DECODE_SIZE_ARITH = prove
 (`!a y p:num. 1 <= y /\ a + 1 <= p ==> a * y + 1 <= y * p`,
  REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `(a + 1) * y` THEN
  ASM_SMT_TAC[LE_MULT2]);;

let ABC_ASSEMBLY_PACKET_SIZE = prove
 (`!(sc:real#num) (s:num) (q:num)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int)).
        abc_decoder_packet_sys_strong s P (abc_scale_a sc) q
        ==> ?e N. !p. N <= p /\ prime p
                      ==> CARD(abc_decoder_packet_v (P p)) <= p EXP e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_decoder_packet_sys_strong] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`(s + 1) * s EXP 3`; `4 * s EXP 2 * q + 1`] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
  ASM_REWRITE_TAC[abc_decoder_packet_strong] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC(ARITH_RULE `y <= z ==> (x:num) <= y ==> x <= z`) THEN
  ASM_SMT_TAC[EXP_EXP; EXP_MONO_LE_IMP; EXP_ADD; MULT_ASSOC;
    ABC_ASSEMBLY_DECODE_SIZE_ARITH; EXP_EQ_0]);;
