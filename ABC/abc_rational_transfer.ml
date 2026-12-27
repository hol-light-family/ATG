(* ========================================================================= *)
(* Transfer of the finite obstruction to integer probes: applied over Q,     *)
(* the number-field obstruction implies the integer one                      *)
(* (ABC_RATIONAL_INTEGER_OBSTRUCTION_OF_FINITE_OBSTRUCTION). Divisibility    *)
(* savings give a light function on the places with mean -s that bounds,     *)
(* at each place, the entries of one of the three matrices (at the           *)
(* infinite places the first, at a finite place the one whose divisor is     *)
(* not a unit there: ABC_RATIONAL_SAVING_PLACE); integers bounded by exp b   *)
(* are bounded by exp(arch b) at every place (ABC_RATIONAL_PLACE_UPPER).     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Number fields k:A ring, places, absolute values, the gauge and the      *)
(*   mean (tr_arith_gauge_has_mean) as in Tensor/tr_arith_place_defs.ml and  *)
(*   Tensor/tr_arith_gauge_basic.ml; an integer n in the field is            *)
(*   ring_of_int k n.                                                        *)
(* - ABC_RATIONAL_SAVING_PLACE and ABC_RATIONAL_PLACE_UPPER are stated for   *)
(*   k with number_field k; the alternatives are the i < 3, the rows and     *)
(*   columns range over the carriers of ABC/abc_rational_saving.ml.          *)
(* - Lemmas: ABC_RATIONAL_TRANSFER_INF_ABV (the absolute value of an         *)
(*   integer at an infinite place), ABC_RATIONAL_TRANSFER_CHOOSE_DIVISOR     *)
(*   (at a finite place all but one of three pairwise coprime numbers have   *)
(*   absolute value 1), ABC_RATIONAL_TRANSFER_Q, _INTEGERS, _RED (the model  *)
(*   of Q, its integers and their reduction modulo p).                       *)
(* - The proof of ABC_RATIONAL_INTEGER_OBSTRUCTION_OF_FINITE_OBSTRUCTION     *)
(*   cites the theorem ABC_FINITE_OBSTRUCTION of                             *)
(*   ABC/abc_assembly_assemble.ml (which this file therefore needs), the     *)
(*   obstruction over the number fields inside C (head of                    *)
(*   ABC/abc_obstruction.ml), and uses it at the model of Q,                 *)
(*   subfield_generated complex_ring of the empty set, with the probe data   *)
(*   built from the integer matrices (alternatives ixnums 3 with first       *)
(*   Ixn 0). So the theorem states the integer obstruction without           *)
(*   hypothesis; no proposition names it (encoding: the head of              *)
(*   ABC/abc_rational_integer_obstruction.ml).                               *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_obstruction.ml";;
needs "ABC/abc_rational_integer_obstruction.ml";;
needs "Tensor/tr_arith_gauge_basic.ml";;
needs "Tensor/tr_arith_gauge_defs.ml";;
needs "Tensor/tr_arith_place_defs.ml";;
needs "Tensor/tr_arith_place_value.ml";;
needs "ABC/abc_assembly_assemble.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_TRANSFER_INF_ABV = prove
 (`!(k:A ring) w x.
        w IN infinite_places k
        ==> w (ring_of_int k x) = abs(real_of_int x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[infinite_places; IN_IMAGE; complex_embeddings; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; COMPLEX_RING_OF_INT; COMPLEX_NORM_CX]);;

let ABC_RATIONAL_TRANSFER_CHOOSE_DIVISOR = prove
 (`!(k:A ring) P (d:num->num).
        number_field k /\ P IN tr_arith_fin_place k /\
        (!i j. i < 3 /\ j < 3 /\ ~(i = j) ==> coprime(d i,d j))
        ==> ?i. i < 3 /\
                !j. j < 3 /\ ~(j = i)
                    ==> tr_arith_fin_place_abv k P (ring_of_num k (d j)) = &1`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q = tr_arith_fin_place_res_prime (k:A ring) P` THEN
  SUBGOAL_THEN `?i. i < 3 /\ !j. j < 3 /\ ~(j = i) ==> ~(q divides (d:num->num) j)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `?i. i < 3 /\ q divides (d:num->num) i` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `q divides 1` MP_TAC THENL
       [MATCH_MP_TAC(NUMBER_RULE
         `!a b q. coprime(a,b) /\ q divides a /\ q divides b ==> q divides 1`) THEN
        MAP_EVERY EXISTS_TAC [`(d:num->num) i`; `(d:num->num) j`] THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1; TR_ARITH_FIN_PLACE_RES_PRIME]];
      EXISTS_TAC `0` THEN ASM_MESON_TAC[ARITH_RULE `0 < 3`]];
    ALL_TAC] THEN
  EXISTS_TAC `i:num` THEN ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_EQ_ONE_IFF; RING_OF_INT_OF_NUM;
    RING_OF_INT_IN_RING_OF_INTEGERS; TR_ARITH_FIN_PLACE_NAT_CAST_MEM]);;

let ABC_RATIONAL_SAVING_PLACE = prove
 (`!(k:A ring) (rowset:R->bool) (colset:C->bool) (s:real) M.
        number_field k /\ abc_rational_saving rowset colset s M
        ==> ?f:(A->real)+(A->bool)->real.
              tr_arith_gauge_has_mean k f (--s) /\
              !v. v IN tr_arith_place k
                  ==> ?i. i < 3 /\
                          !r c. r IN rowset /\ c IN colset
                                ==> tr_arith_place_abv k v
                                      (ring_of_int k (M i r c)) <=
                                    exp(f v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_rational_saving] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `d:num->num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_char(k:A ring) = 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[number_field]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_of_int (k:A ring) n = ring_0 k <=> n = &0`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT_EQ_0] THEN INTEGER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < 3 ==> ~(ring_of_num k ((d:num->num) i) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  EXISTS_TAC `\v:(A->real)+(A->bool). sum {i | i < 3}
                    (\i. log(tr_arith_place_abv (k:A ring) v
                               (ring_of_num k ((d:num->num) i)))) -
                  tr_arith_gauge_arch v s` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `--s = sum {i:num | i < 3} (\i. &0) - s` SUBST1_TAC THENL
     [REWRITE_TAC[SUM_0] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC TR_ARITH_GAUGE_HAS_MEAN_SUB THEN
    ASM_SIMP_TAC[TR_ARITH_GAUGE_HAS_MEAN_ARCH] THEN
    MATCH_MP_TAC TR_ARITH_GAUGE_HAS_MEAN_SUM THEN
    ASM_SMT_TAC[FINITE_NUMSEG_LT; TR_ARITH_GAUGE_HAS_MEAN_LOG; RING_OF_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[TR_ARITH_FORALL_IN_PLACE] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN EXISTS_TAC `0` THEN
    ASM_SIMP_TAC[ARITH; TR_ARITH_PLACE_ABV_INF; tr_arith_gauge_arch; tr_arith_place_is_inf;
      GSYM RING_OF_INT_OF_NUM; ABC_RATIONAL_TRANSFER_INF_ABV; int_of_num_th; REAL_ABS_NUM];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_TRANSFER_CHOOSE_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[TR_ARITH_PLACE_ABV_FIN;
    tr_arith_gauge_arch; tr_arith_place_is_inf; REAL_SUB_RZERO] THEN
  SUBGOAL_THEN
   `sum {j | j < 3}
      (\j. log(tr_arith_fin_place_abv (k:A ring) P (ring_of_num k ((d:num->num) j)))) =
    log(tr_arith_fin_place_abv k P (ring_of_num k (d i)))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `sum {j | j < 3}
        (\j. if j = i then log(tr_arith_fin_place_abv (k:A ring) P
                                (ring_of_num k ((d:num->num) i)))
             else &0)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_EQ; LOG_1];
      ASM_REWRITE_TAC[SUM_DELTA; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < tr_arith_fin_place_abv (k:A ring) P (ring_of_num k ((d:num->num) i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV; absolute_value; RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EXP_LOG] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `r:R`; `c:C`]) THEN
  ASM_REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:int` SUBST1_TAC) THEN
  REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_OF_NUM] THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_ABV) THEN
  ASM_REWRITE_TAC[absolute_value] THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_of_num k ((d:num->num) i):A`;
                             `ring_of_int k (q:int):A`] o CONJUNCT1 o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; TR_ARITH_FIN_PLACE_ABV_LE_ONE;
    RING_OF_INT_IN_RING_OF_INTEGERS]);;

let ABC_RATIONAL_PLACE_UPPER = prove
 (`!(k:A ring) (b:real) (n:int) v.
        number_field k /\ abs(real_of_int n) <= exp b /\
        v IN tr_arith_place k
        ==> tr_arith_place_abv k v (ring_of_int k n) <=
            exp(tr_arith_gauge_arch v b)`,
  ASM_SMT_TAC[TR_ARITH_IN_PLACE; TR_ARITH_PLACE_ABV_INF; TR_ARITH_PLACE_ABV_FIN;
    tr_arith_gauge_arch; tr_arith_place_is_inf; ABC_RATIONAL_TRANSFER_INF_ABV; REAL_EXP_0;
    TR_ARITH_FIN_PLACE_ABV_LE_ONE; RING_OF_INT_IN_RING_OF_INTEGERS]);;

let ABC_RATIONAL_TRANSFER_Q = prove
 (`number_field (subfield_generated complex_ring {}) /\
   (!n. ring_of_int (subfield_generated complex_ring {}) n =
        Cx(real_of_int n)) /\
   (!n. ring_of_int (subfield_generated complex_ring {}) n =
        ring_0 (subfield_generated complex_ring {}) <=> n = &0)`,
  ASM_SMT_TAC[NUMBER_FIELD_PRIME_SUBFIELD; FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING;
    RING_OF_INT_SUBFIELD_GENERATED; COMPLEX_RING_OF_INT; SUBFIELD_GENERATED;
    COMPLEX_RING_CLAUSES; CX_INJ]);;

let ABC_RATIONAL_TRANSFER_INTEGERS = prove
 (`ring_carrier (ring_of_integers (subfield_generated complex_ring {})) =
      {Cx(real_of_int n) | n IN (:int)} /\
   ring_0 (ring_of_integers (subfield_generated complex_ring {})) = Cx(&0) /\
   ring_1 (ring_of_integers (subfield_generated complex_ring {})) = Cx(&1) /\
   ring_neg (ring_of_integers (subfield_generated complex_ring {})) = (--) /\
   ring_add (ring_of_integers (subfield_generated complex_ring {})) = (+) /\
   ring_mul (ring_of_integers (subfield_generated complex_ring {})) = ( * )`,
  ASM_SIMP_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER; FIELD_COMPLEX_RING;
    COMPLEX_RING_OF_INT; ring_of_integers; SUBRING_GENERATED; SUBFIELD_GENERATED;
    COMPLEX_RING_CLAUSES]);;

let ABC_RATIONAL_TRANSFER_RED = prove
 (`!p. ring_homomorphism
         (ring_of_integers (subfield_generated complex_ring {}),
          integer_mod_ring p)
         (\z:complex. ring_of_int (integer_mod_ring p) (int_of_real (Re z))) /\
       !n. (\z:complex. ring_of_int (integer_mod_ring p) (int_of_real (Re z)))
             (Cx(real_of_int n)) =
           ring_of_int (integer_mod_ring p) n`,
  GEN_TAC THEN CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[RE_CX; int_tybij]] THEN
  REWRITE_TAC[ring_homomorphism; ABC_RATIONAL_TRANSFER_INTEGERS; IMP_CONJ;
    RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC; IN_UNIV; SUBSET; FORALL_IN_IMAGE; RE_CX; int_tybij;
    RING_OF_INT; GSYM CX_MUL; RE_NEG; RE_ADD] THEN
  ASM_SMT_TAC[int_neg_th; int_add_th; int_mul_th; int_tybij; RING_OF_INT_NEG; RING_OF_INT_ADD;
    RING_OF_INT_MUL; int_of_num_th; RING_OF_INT_CLAUSES]);;

let ABC_RATIONAL_INTEGER_OBSTRUCTION_OF_FINITE_OBSTRUCTION = prove
 (`!sc seed.
      abc_scale sc /\ abc_seed sc seed
      ==> ~(?growth. !N0. ?Td. N0 <= Td /\
              ?(rowset:idx->bool) (colset:idx->bool)
               (M:num->num->idx->idx->int).
                FINITE rowset /\ ~(rowset = {}) /\
                FINITE colset /\ ~(colset = {}) /\
                CARD rowset <= Td EXP growth /\
                CARD colset <= Td EXP growth /\
                log(&(CARD rowset)) <=
                &(abc_scale_n sc) + log(&(CARD colset)) /\
                (!i. i < abc_scale_big_n sc
                     ==> abc_rational_good_probe rowset colset
                           (abc_scale_zeta sc * (&Td * abc_seed_h seed i))
                           (&Td * abc_seed_h seed i) (M i)) /\
                !N1. ?p. N1 <= p /\ prime p /\ ~(p = 2) /\
                  !target. target < abc_scale_big_n sc
                    ==> abc_has_cert (integer_mod_ring p) p (abc_seed_s seed)
                          (abc_seed_axis seed) {i | i < abc_scale_big_n sc}
                          {l | l < 3} rowset colset
                          (\i x. ring_of_int
                                   (abc_witt_w p (abc_seed_s seed)
                                      (integer_mod_ring p))
                                   (abc_seed_z seed i x))
                          (\i l r c. ring_of_int (integer_mod_ring p)
                                                 (M i l r c))
                          0 target
                          (abc_scale_cstar sc *
                           (&Td * &p pow (abc_seed_s seed - 1)))
                          (abc_scale_rho sc *
                           (&Td * &p pow (abc_seed_s seed - 1))))`,
  MP_TAC ABC_FINITE_OBSTRUCTION THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`sc:real#num`; `seed:abc_seed`;
                                `{}:complex->bool`]) THEN
  ASM_REWRITE_TAC[ABC_RATIONAL_TRANSFER_Q; CONTRAPOS_THM; abc_seed_gives_probes] THEN
  DISCH_THEN(X_CHOOSE_TAC `growth:num`) THEN EXISTS_TAC `growth:num` THEN
  X_GEN_TAC `N0:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N0 + 1`) THEN
  DISCH_THEN(X_CHOOSE_THEN `Td:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `rowset:idx->bool` (X_CHOOSE_THEN `colset:idx->bool`
      (X_CHOOSE_THEN `M:num->num->idx->idx->int` STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `Td:num` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `abc_loose_probe_data_mk rowset colset (ixnums 3) (Ixn 0)
      (\i. &Td * abc_seed_h seed i)
      (\i l r c. ring_of_int (subfield_generated complex_ring {})
                   ((M:num->num->idx->idx->int) i (@j. l = Ixn j) r c))` THEN
  ASM_REWRITE_TAC[abc_probe_data; abc_loose_probe_data; abc_loose_probe_data_saves;
    abc_loose_probe_data_row; abc_loose_probe_data_col; abc_loose_probe_data_alt;
    abc_loose_probe_data_first; abc_loose_probe_data_h; abc_loose_probe_data_probe] THEN
  SUBGOAL_THEN
   `!i. i < abc_scale_big_n sc
        ==> (!l r c. l < 3 /\ r IN rowset /\ c IN colset
                     ==> abs(real_of_int((M:num->num->idx->idx->int) i l r c)) <=
                         exp(&3 * (&Td * abc_seed_h seed i))) /\
            abc_rational_saving rowset colset
              (abc_scale_zeta sc * (&Td * abc_seed_h seed i)) (M i) /\
            (!l r c c'. l < 3 /\ ~(l = 0) /\ r IN rowset /\ c IN colset /\
                        c' IN colset ==> M i 0 r c * M i l r c' = &0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_rational_good_probe];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < abc_scale_big_n sc ==> &0 < abc_seed_h seed i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_seed; REAL_POW_LT; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TR_BASIC_FINITE_IXNUMS];
    REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN MESON_TAC[ARITH_RULE `0 < 3`];
    EXISTS_TAC `Ixn 1` THEN
  REWRITE_TAC[TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ; ARITH] THEN
  MESON_TAC[ARITH_RULE `1 < 3`];
    ASM_SMT_TAC[TR_BASIC_CARD_IXNUMS; abc_scale];
    ASM_SMT_TAC[REAL_LT_MUL];
    REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS];
    REWRITE_TAC[IN_ELIM_THM; TR_BASIC_IN_IXNUMS] THEN
  ASM_SMT_TAC[ABC_RATIONAL_PLACE_UPPER;
    ABC_RATIONAL_TRANSFER_Q];
    REWRITE_TAC[IN_ELIM_THM; TR_BASIC_IN_IXNUMS] THEN
  REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ABC_COST_SWITCH_DECODE_LEMMA; TR_BASIC_IDX_INJ;
                              CONJUNCT2(CONJUNCT2 ABC_RATIONAL_TRANSFER_Q)]) THEN
    REWRITE_TAC[ABC_COST_SWITCH_DECODE_LEMMA;
                CONJUNCT2(CONJUNCT2 ABC_RATIONAL_TRANSFER_Q)] THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "abc_rational_saving")) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`j:num`; `r:idx`; `c:idx`; `c':idx`] o
             CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[INT_ENTIRE];
    UNDISCH_TAC `abc_seed sc seed` THEN REWRITE_TAC[abc_seed] THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(a:real) * b * c = b * a * c`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated complex_ring {}`; `rowset:idx->bool`;
                 `colset:idx->bool`;
                 `abc_scale_zeta sc * (&Td * abc_seed_h seed i)`;
                 `(M:num->num->idx->idx->int) i`] ABC_RATIONAL_SAVING_PLACE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_RATIONAL_TRANSFER_Q];
    ALL_TAC] THEN
  REWRITE_TAC[tr_arith_gauge_has_mean] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(complex->real)+(complex->bool)->real`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:(complex->real)+(complex->bool)->real` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `v:(complex->real)+(complex->bool)` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:(complex->real)+(complex->bool)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `Ixn j` THEN
  REWRITE_TAC[TR_BASIC_IN_IXNUMS; ABC_COST_SWITCH_DECODE_LEMMA] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
    X_GEN_TAC `N1:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N1:num` o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "abc_has_cert")) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `\z:complex. ring_of_int (integer_mod_ring p) (int_of_real (Re z))` THEN
  REWRITE_TAC[ABC_RATIONAL_TRANSFER_RED; abc_seed_certified; abc_loose_probe_data_alt;
    abc_loose_probe_data_row; abc_loose_probe_data_col; abc_loose_probe_data_probe;
    abc_loose_probe_data_first] THEN
  X_GEN_TAC `target:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `p:num`; `abc_seed_s seed`; `abc_seed_axis seed`;
    `{i:num | i < abc_scale_big_n sc}`; `{l:num | l < 3}`;
    `rowset:idx->bool`; `colset:idx->bool`;
    `\i x. ring_of_int (abc_witt_w p (abc_seed_s seed) (integer_mod_ring p))
             (abc_seed_z seed i x)`;
    `\i l r c. ring_of_int (integer_mod_ring p)
                 ((M:num->num->idx->idx->int) i l r c)`;
    `0`; `target:num`;
    `abc_scale_cstar sc * (&Td * &p pow (abc_seed_s seed - 1))`;
    `abc_scale_rho sc * (&Td * &p pow (abc_seed_s seed - 1))`;
    `Ixn`; `I:idx->idx`; `I:idx->idx`;
    `\i l r c. (\z:complex. ring_of_int (integer_mod_ring p) (int_of_real (Re z)))
                 (ring_of_int (subfield_generated complex_ring {})
                    ((M:num->num->idx->idx->int) i (@j. l = Ixn j) r c))`]
   ABC_RATIONAL_HAS_CERT_RELABEL) THEN
  REWRITE_TAC[IMAGE_I; I_THM; GSYM ixnums] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; ARITH; ABC_COST_SWITCH_DECODE_LEMMA; ABC_RATIONAL_TRANSFER_Q;
      RE_CX; int_tybij];
    REWRITE_TAC[]]]);;
