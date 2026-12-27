(* ========================================================================= *)
(* Hilbert's tenth problem over Q: the primes of the field L = Q(sqrt 2, i)  *)
(* and the norm from L to Q.                                                 *)
(*                                                                           *)
(* The field L = sqrt2i_field of H10/lfield.ml is the field of the eighth    *)
(* roots of unity: zeta = (1 + i) / sqrt 2, in coordinates                   *)
(* ((0,1/2),(0,1/2)), has order 8 and generates L (SQRT2I_ZETA). The         *)
(* decomposition law of cyclotomic fields                                    *)
(* (CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION, ANT/cyclotomic_split.ml) then      *)
(* gives, for a prime ideal P of the integers of L over an odd prime p:      *)
(*                                                                           *)
(* - P is unramified over p (LFP_DECOMPOSITION), so that the valuation at P  *)
(*   of a rational number is its p-adic valuation                            *)
(*   (SQRT2I_VALUATION_RATIONAL, SQRT2I_PMULT_RATIONAL);                     *)
(* - if p = 1 mod 8 then p splits completely: the residue field of P is the  *)
(*   prime field with p elements (SQRT2I_SPLIT_PRIME).                       *)
(*                                                                           *)
(* Every prime number lies under some prime of L (SQRT2I_PRIME_OVER_EXISTS). *)
(*                                                                           *)
(* The norm N = sqrt2i_norm is the product of the four conjugates, and the   *)
(* automorphisms of L permute the primes over p (Elliptic/nfauto.ml);        *)
(* hence, for an odd prime p:                                                *)
(*                                                                           *)
(* - if x is integral at all primes over p and has positive valuation at     *)
(*   one of them, then p divides N(x) (SQRT2I_NORM_PMULT);                   *)
(* - if x = 1 modulo the n-th power of every prime over p, then              *)
(*   N(x) = 1 mod p^n (SQRT2I_NORM_CONG_1).                                  *)
(*                                                                           *)
(* Congruences are in the form nf_pmult of Elliptic/nfreduce.ml:             *)
(* nf_pmult k P n x says that x is zero or has valuation at least n at P.    *)
(* These are the facts about L used by M. Bhargava and A. Burungale, "A      *)
(* Diophantine definition of Z in Q" (arXiv 2611.16130).                     *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

needs "H10/lfield.ml";;
needs "Elliptic/nfauto.ml";;
needs "Elliptic/nfreduce.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/cyclotomic_split.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* L is the field of the eighth roots of unity.                              *)
(* ------------------------------------------------------------------------- *)

let LFP_DIVIDES_8 = prove
 (`!d:num. d divides 8 /\ ~(d divides 4) ==> d = 8`,
  GEN_TAC THEN ASM_CASES_TAC `d < 9` THENL
   [POP_ASSUM MP_TAC THEN SPEC_TAC(`d:num`,`d:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_SMT_TAC[DIVIDES_LE]]);;

let LFP_RING_POW_SQUARES = prove
 (`!r x:A. x IN ring_carrier r
           ==> ring_pow r x 4 = ring_pow r (ring_pow r x 2) 2 /\
               ring_pow r x 8 =
               ring_pow r (ring_pow r (ring_pow r x 2) 2) 2`,
  ASM_SMT_TAC[RING_POW_POW]);;

let LFP_ZETA_POWERS = prove
 (`((&0,&1 / &2),(&0,&1 / &2)) IN ring_carrier sqrt2i_field /\
   ring_pow sqrt2i_field ((&0,&1 / &2),(&0,&1 / &2)) 2 =
   ((&0,&0),(&1,&0)) /\
   ring_pow sqrt2i_field ((&0,&1 / &2),(&0,&1 / &2)) 4 =
   ((-- &1,&0),(&0,&0)) /\
   ring_pow sqrt2i_field ((&0,&1 / &2),(&0,&1 / &2)) 8 =
   ((&1,&0),(&0,&0))`,
  SUBGOAL_THEN
   `((&0,&1 / &2),(&0,&1 / &2)) IN ring_carrier sqrt2i_field`
  ASSUME_TAC THENL
   [SIMP_TAC[SQRT2I_FIELD_CLAUSES; RATIONAL_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow sqrt2i_field ((&0,&1 / &2),(&0,&1 / &2)) 2 =
    ((&0,&0),(&1,&0)) /\
    ring_pow sqrt2i_field ((&0,&0),(&1,&0)) 2 = ((-- &1,&0),(&0,&0)) /\
    ring_pow sqrt2i_field ((-- &1,&0),(&0,&0)) 2 = ((&1,&0),(&0,&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SWD_RING_POW_2; SQRT2I_FIELD_CLAUSES; PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SMT_TAC[LFP_RING_POW_SQUARES]);;

let LFP_PRIME_SUBFIELD = prove
 (`!r s. rational r
         ==> ((r,&0),(&0,&0)) IN
             ring_carrier(subfield_generated sqrt2i_field s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sqrt2i_field`; `{}:(real#real)#(real#real)->bool`;
                 `s:(real#real)#(real#real)->bool`]
    SUBFIELD_GENERATED_MONO) THEN
  REWRITE_TAC[EMPTY_SUBSET; SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE; SQRT2I_EMBED;
    EMPTY_SUBSET; IMAGE_CLAUSES; SUBFIELD_GENERATED_RATIONAL_FIELD_EMPTY;
    FIELD_RATIONAL_FIELD; IN_IMAGE; IN_RATIONAL_FIELD]);;

let SQRT2I_ZETA = prove
 (`((&0,&1 / &2),(&0,&1 / &2)) IN ring_carrier sqrt2i_field /\
   ring_pow sqrt2i_field ((&0,&1 / &2),(&0,&1 / &2)) 2 =
   ((&0,&0),(&1,&0)) /\
   ring_order sqrt2i_field ((&0,&1 / &2),(&0,&1 / &2)) = 8 /\
   subfield_generated sqrt2i_field {((&0,&1 / &2),(&0,&1 / &2))} =
   sqrt2i_field`,
  REWRITE_TAC[LFP_ZETA_POWERS] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`sqrt2i_field`; `((&0,&1 / &2),(&0,&1 / &2))`; `8`]
      RING_POW_EQ_1) THEN
    MP_TAC(ISPECL [`sqrt2i_field`; `((&0,&1 / &2),(&0,&1 / &2))`; `4`]
      RING_POW_EQ_1) THEN
    REWRITE_TAC[LFP_ZETA_POWERS; SQRT2I_FIELD_CLAUSES; PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN MESON_TAC[LFP_DIVIDES_8];
    ALL_TAC] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET; SUBSET; FORALL_PAIR_THM;
              SQRT2I_FIELD_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `c:real`; `d:real`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `K = subfield_generated sqrt2i_field {((&0,&1 / &2),(&0,&1 / &2))}` THEN
  SUBGOAL_THEN
   `ring_1 sqrt2i_field IN ring_carrier K /\
    (!u. u IN ring_carrier K
         ==> ring_neg sqrt2i_field u IN ring_carrier K) /\
    (!u v. u IN ring_carrier K /\ v IN ring_carrier K
           ==> ring_add sqrt2i_field u v IN ring_carrier K) /\
    (!u v. u IN ring_carrier K /\ v IN ring_carrier K
           ==> ring_mul sqrt2i_field u v IN ring_carrier K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_ADD; RING_NEG; RING_1; SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `((&0,&1 / &2),(&0,&1 / &2)) IN ring_carrier K`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_GENERATED_INC_GEN; LFP_ZETA_POWERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!r. rational r ==> ((r,&0),(&0,&0)) IN ring_carrier K`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[LFP_PRIME_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((&0,&0),(&1,&0)) IN ring_carrier K /\
    ((&0,&1),(&0,&0)) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `((&0,&0),(&1,&0)) =
      ring_mul sqrt2i_field ((&0,&1 / &2),(&0,&1 / &2))
                            ((&0,&1 / &2),(&0,&1 / &2)) /\
      ((&0,&1),(&0,&0)) =
      ring_mul sqrt2i_field ((&0,&1 / &2),(&0,&1 / &2))
       (ring_add sqrt2i_field (ring_1 sqrt2i_field)
         (ring_neg sqrt2i_field
           (ring_mul sqrt2i_field ((&0,&1 / &2),(&0,&1 / &2))
                                  ((&0,&1 / &2),(&0,&1 / &2)))))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[SQRT2I_FIELD_CLAUSES; PAIR_EQ] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      REPEAT(FIRST_ASSUM MATCH_MP_TAC ORELSE CONJ_TAC) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((a,b),(c,d)) =
    ring_add sqrt2i_field
     (ring_add sqrt2i_field ((a,&0),(&0,&0))
       (ring_mul sqrt2i_field ((b,&0),(&0,&0)) ((&0,&1),(&0,&0))))
     (ring_mul sqrt2i_field
       (ring_add sqrt2i_field ((c,&0),(&0,&0))
         (ring_mul sqrt2i_field ((d,&0),(&0,&0)) ((&0,&1),(&0,&0))))
       ((&0,&0),(&1,&0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SQRT2I_FIELD_CLAUSES; PAIR_EQ] THEN REAL_ARITH_TAC;
    REPEAT(FIRST_ASSUM MATCH_MP_TAC ORELSE CONJ_TAC) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition of odd primes: they are unramified.                     *)
(* ------------------------------------------------------------------------- *)

let LFP_ODD_PRIME_NDIVIDES_8 = prove
 (`!p. prime p /\ ~(p = 2) ==> ~(p divides 8)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`3`; `p:num`; `2`] PRIME_DIVEXP) THEN
  ASM_SMT_TAC[DIVIDES_PRIME_PRIME; PRIME_2]);;

let LFP_DECOMPOSITION = prove
 (`!p P. prime p /\ ~(p = 2) /\
         prime_ideal (ring_of_integers sqrt2i_field) P /\
         ring_of_num sqrt2i_field p IN P
         ==> ramification_index
               (integer_ring,ring_of_integers sqrt2i_field)
               (ring_of_int sqrt2i_field) P = 1 /\
             residue_degree
               (integer_ring,ring_of_integers sqrt2i_field)
               (ring_of_int sqrt2i_field) P = order 8 p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sqrt2i_field`; `((&0,&1 / &2),(&0,&1 / &2))`; `8`;
                 `p:num`; `0`; `8`] CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION) THEN
  ASM_SMT_TAC[SQRT2I_FIELD_NUMBER_FIELD; SQRT2I_ZETA; LFP_ODD_PRIME_NDIVIDES_8;
    PHI_1]);;

(* ------------------------------------------------------------------------- *)
(* Valuations of rational numbers at the primes over an odd prime.           *)
(* ------------------------------------------------------------------------- *)

let SQRT2I_VALUATION_RATIONAL = prove
 (`!p P x. prime p /\ ~(p = 2) /\
           prime_ideal (ring_of_integers sqrt2i_field) P /\
           ring_of_num sqrt2i_field p IN P /\ rational x /\ ~(x = &0)
           ==> dedekind_valuation
                 (ring_of_integers sqrt2i_field,sqrt2i_field) I P
                 ((x,&0),(&0,&0)) =
               dedekind_valuation
                 (ring_of_integers rational_field,rational_field) I
                 (rat_prime p) x`,
  ASM_SMT_TAC[NF_PRIME_OVER; SQRT2I_FIELD_NUMBER_FIELD; LFP_DECOMPOSITION;
    NF_VALUATION_RATIONAL; SQRT2I_EMBED; RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let SQRT2I_PMULT_RATIONAL = prove
 (`!p P n x. prime p /\ ~(p = 2) /\
             prime_ideal (ring_of_integers sqrt2i_field) P /\
             ring_of_num sqrt2i_field p IN P /\ rational x
             ==> (nf_pmult sqrt2i_field P n ((x,&0),(&0,&0)) <=>
                  nf_pmult rational_field (rat_prime p) n x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nf_pmult; SQRT2I_FIELD_CLAUSES; RATIONAL_FIELD_CLAUSES;
              IN_RATIONAL_FIELD; PAIR_EQ; RATIONAL_NUM] THEN
  ASM_SMT_TAC[SQRT2I_VALUATION_RATIONAL]);;

(* ------------------------------------------------------------------------- *)
(* The conjugates of an element.                                             *)
(* ------------------------------------------------------------------------- *)

let LFP_CONJUGATES_PMULT = prove
 (`!p n x.
        prime p /\
        (!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
             ring_of_num sqrt2i_field p IN P
             ==> nf_pmult sqrt2i_field P n x)
        ==> (!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
                 ring_of_num sqrt2i_field p IN P
                 ==> nf_pmult sqrt2i_field P n
                      (quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) x)) /\
            (!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
                 ring_of_num sqrt2i_field p IN P
                 ==> nf_pmult sqrt2i_field P n (sqrt2i_sigma x)) /\
            (!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
                 ring_of_num sqrt2i_field p IN P
                 ==> nf_pmult sqrt2i_field P n
                      (sqrt2i_sigma
                        (quadratic_conj sqrt2_field
                           ((&0,&0),(-- &1,&0)) x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`sqrt2i_field`; `quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0))`;
    `p:num`; `n:num`; `x:(real#real)#(real#real)`]
   NF_AUTOMORPHISM_PMULT) THEN
  ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD; CONJUNCT1 SQRT2I_CONJ] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`sqrt2i_field`; `sqrt2i_sigma`;
    `p:num`; `n:num`; `x:(real#real)#(real#real)`]
   NF_AUTOMORPHISM_PMULT) THEN
  ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD; CONJUNCT1 SQRT2I_SIGMA] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`sqrt2i_field`; `sqrt2i_sigma`; `p:num`; `n:num`;
    `quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0))
       (x:(real#real)#(real#real))`]
   NF_AUTOMORPHISM_PMULT) THEN
  ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD; CONJUNCT1 SQRT2I_SIGMA]);;

let LFP_CONJUGATES_SUB_1 = prove
 (`(!x. quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0))
          (ring_sub sqrt2i_field x (ring_1 sqrt2i_field)) =
        ring_sub sqrt2i_field
          (quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) x)
          (ring_1 sqrt2i_field)) /\
   (!x. sqrt2i_sigma (ring_sub sqrt2i_field x (ring_1 sqrt2i_field)) =
        ring_sub sqrt2i_field (sqrt2i_sigma x) (ring_1 sqrt2i_field))`,
  REWRITE_TAC[FORALL_PAIR_THM; SQRT2I_FIELD_CLAUSES; LFD_SIGMA; LFD_CONJ;
              PAIR_EQ] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The norm of an element divisible by a prime over p.                       *)
(* ------------------------------------------------------------------------- *)

let SQRT2I_NORM_PMULT = prove
 (`!p x. prime p /\ ~(p = 2) /\ x IN ring_carrier sqrt2i_field /\
         (!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
              ring_of_num sqrt2i_field p IN P
              ==> nf_pint sqrt2i_field P x) /\
         (?P. prime_ideal (ring_of_integers sqrt2i_field) P /\
              ring_of_num sqrt2i_field p IN P /\
              nf_pmult sqrt2i_field P 1 x)
         ==> nf_pmult rational_field (rat_prime p) 1 (sqrt2i_norm x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `P0:(real#real)#(real#real)->bool`
        STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`p:num`; `0`; `x:(real#real)#(real#real)`]
    LFP_CONJUGATES_PMULT) THEN
  ASM_REWRITE_TAC[NF_PMULT_0] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sqrt2i_field`; `P0:(real#real)#(real#real)->bool`;
                 `p:num`] NF_PRIME_OVER) THEN
  ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM SQRT2I_PMULT_RATIONAL; SQRT2I_NORM] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP SQRT2I_NORM_CONJUGATES) THEN
  MP_TAC(ISPECL
   [`sqrt2i_field`; `P0:(real#real)#(real#real)->bool`; `1`; `0`;
    `ring_mul sqrt2i_field x
       (quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) x)`;
    `ring_mul sqrt2i_field (sqrt2i_sigma x)
       (sqrt2i_sigma (quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) x))`]
   NF_PMULT_MUL) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`sqrt2i_field`; `P0:(real#real)#(real#real)->bool`; `1`; `0`;
      `x:(real#real)#(real#real)`;
      `quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0))
         (x:(real#real)#(real#real))`]
     NF_PMULT_MUL);
    MP_TAC(ISPECL
     [`sqrt2i_field`; `P0:(real#real)#(real#real)->bool`; `0`; `0`;
      `sqrt2i_sigma x`;
      `sqrt2i_sigma (quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) x)`]
     NF_PMULT_MUL)] THEN
  ASM_SMT_TAC[SQRT2I_FIELD_NUMBER_FIELD; NF_PMULT_0]);;

(* ------------------------------------------------------------------------- *)
(* The norm of an element congruent to 1 modulo the primes over p.           *)
(* ------------------------------------------------------------------------- *)

let SQRT2I_NORM_CONG_1 = prove
 (`!p n x. prime p /\ ~(p = 2) /\ x IN ring_carrier sqrt2i_field /\
           (!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
                ring_of_num sqrt2i_field p IN P
                ==> nf_pmult sqrt2i_field P n
                      (ring_sub sqrt2i_field x (ring_1 sqrt2i_field)))
           ==> nf_pmult rational_field (rat_prime p) n
                 (sqrt2i_norm x - &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sqrt2i_field`; `p:num`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE_Q_EXISTS) THEN
  ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:(real#real)#(real#real)->bool`
    STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[GSYM SQRT2I_PMULT_RATIONAL; RATIONAL_CLOSED; SQRT2I_NORM] THEN
  SUBGOAL_THEN
   `((sqrt2i_norm x - &1,&0),(&0,&0)) =
    ring_sub sqrt2i_field
     (ring_mul sqrt2i_field
       (ring_mul sqrt2i_field x
          (quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) x))
       (ring_mul sqrt2i_field (sqrt2i_sigma x)
          (sqrt2i_sigma
            (quadratic_conj sqrt2_field ((&0,&0),(-- &1,&0)) x))))
     (ring_1 sqrt2i_field)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SQRT2I_NORM_CONJUGATES; SQRT2I_FIELD_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `n:num`;
                 `ring_sub sqrt2i_field x (ring_1 sqrt2i_field)`]
    LFP_CONJUGATES_PMULT) THEN
  ASM_SMT_TAC[LFP_CONJUGATES_SUB_1; LFD_CONJ_CARRIER; SQRT2I_SIGMA;
    NF_PMULT_MUL_ONE; SQRT2I_FIELD_NUMBER_FIELD; RING_MUL; NF_PRIME_OVER]);;

(* ------------------------------------------------------------------------- *)
(* Primes that are 1 mod 8 split completely.                                 *)
(* ------------------------------------------------------------------------- *)

let SQRT2I_SPLIT_PRIME = prove
 (`!p P. prime p /\ (p == 1) (mod 8) /\
         prime_ideal (ring_of_integers sqrt2i_field) P /\
         ring_of_num sqrt2i_field p IN P
         ==> ~(P = {ring_0 sqrt2i_field}) /\
             ring_char(nf_residue_field sqrt2i_field P) = p /\
             CARD(ring_carrier(nf_residue_field sqrt2i_field P)) = p /\
             ramification_index
               (integer_ring,ring_of_integers sqrt2i_field)
               (ring_of_int sqrt2i_field) P = 1 /\
             (!y. y IN ring_carrier(nf_residue_field sqrt2i_field P)
                  ==> ?n. y = ring_of_int
                               (nf_residue_field sqrt2i_field P) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`sqrt2i_field`; `P:(real#real)#(real#real)->bool`;
                 `p:num`] NF_PRIME_OVER) THEN
  ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CONG];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL LFP_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `CARD(ring_carrier(nf_residue_field sqrt2i_field P)) = p`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_IDEAL_NORM_PRIME_Q; SQRT2I_FIELD_NUMBER_FIELD;
     ideal_norm; nf_residue_field; ORDER_EQ_1; EXP_1];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`sqrt2i_field`; `P:(real#real)#(real#real)->bool`]
    NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[SQRT2I_FIELD_NUMBER_FIELD] THEN STRIP_TAC THEN
  ABBREV_TAC `f = nf_residue_field sqrt2i_field P` THEN
  SUBGOAL_THEN
   `{ring_of_int (f:((real#real)#(real#real)->bool)ring) n | n IN (:int)} =
    ring_carrier f`
  MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; RING_OF_INT];
      MP_TAC(ISPEC `f:((real#real)#(real#real)->bool)ring`
        CARD_PRIME_SUBRING) THEN
      ASM_SMT_TAC[PRIME_0]];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Every prime number lies under a prime of L.                               *)
(* ------------------------------------------------------------------------- *)

let SQRT2I_PRIME_OVER_EXISTS = prove
 (`!p. prime p
       ==> ?P. prime_ideal (ring_of_integers sqrt2i_field) P /\
               ring_of_num sqrt2i_field p IN P`,
  ASM_SMT_TAC[NUMBER_FIELD_PRIME_IDEAL_ABOVE_Q_EXISTS;
    SQRT2I_FIELD_NUMBER_FIELD]);;
