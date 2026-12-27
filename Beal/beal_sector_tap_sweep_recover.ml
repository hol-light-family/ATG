(* ========================================================================= *)
(* The residual value and its integer code at each embedding, and the        *)
(* recovery step of the sweep: literal taps on the codes recover literal     *)
(* taps on the rows of B y, at the same depths (an algebraic integer all of  *)
(* whose conjugates z have |Re z + Im z| < 1 is zero, so the codes of the    *)
(* rows at least as deep determine a row).                                   *)
(*                                                                           *)
(*   beal_stap_residual_value k A B r a sg y : complex    the residual value *)
(*   beal_stap_residual_code k A B r a sg y : int         its integer code   *)
(*   BEAL_STAP_RESIDUAL_VALUE_EQ_SUM, BEAL_STAP_RESIDUAL_LATTICE,            *)
(*   BEAL_STAP_RESIDUAL_INJECT, BEAL_STAP_RESIDUAL_RECOVER                   *)
(*                                                                           *)
(* Encoding (Beal/beal_sector_tap_sweep_definitions.ml has the details of    *)
(* beal_stap_residual).                                                      *)
(* - The number field is k:K ring with number_field k; the index set is a    *)
(*   finite set A:M->bool; the matrix is B:M->M->K with integral entries on  *)
(*   A; a residual is the pair r of its data with                            *)
(*   beal_stap_residual k A B h w len r.                                     *)
(* - The two definitions take k, A and B before the arguments r, a, sg, y.   *)
(*   The vector y is y:M->K, used on A. The row b of B y is                  *)
(*   ring_sum k A (\c. ring_mul k (B b c) (y c)); the sum of complex numbers *)
(*   over A is vsum A.                                                       *)
(* - The integer floor of a real x is int_of_real (floor x) (as in           *)
(*   Beal/beal_sector_tap_sweep_price.ml).                                   *)
(* - The embeddings sg. In a hypothesis for all sg                           *)
(*   (BEAL_STAP_RESIDUAL_LATTICE, _INJECT, _RECOVER) sg ranges over          *)
(*   complex_embeddings k; the single sg of BEAL_STAP_RESIDUAL_VALUE_EQ_SUM, *)
(*   which uses the homomorphism property only, is any sg with               *)
(*   ring_homomorphism (k,complex_ring) sg (the elements of                  *)
(*   complex_embeddings k are such).                                         *)
(* - BEAL_STAP_RESIDUAL_RECOVER: the world value y is                        *)
(*   y:I->beal_pc_samples->M->K with y i v b an integer of k for b IN A (v   *)
(*   is the sample variable; w is the function of the widths); the taps are  *)
(*   beal_pc_world_at L W (beal_cone_up (h a)) x, for values of the types    *)
(*   int (the codes) and K (the rows).                                       *)
(* - The typing hypotheses are written out (FINITE A, B integral on A, y and *)
(*   z integral on A, a IN A, the world of BEAL_STAP_RESIDUAL_RECOVER:       *)
(*   beal_pc_world_at is not normalized).                                    *)
(* - Hypotheses for all a and all sg are for a IN A and sg IN                *)
(*   complex_embeddings k.                                                   *)
(* Proofs. BEAL_STAP_RESIDUAL_VALUE_EQ_SUM: sg of a finite sum, exchange of  *)
(* the two sums; BEAL_STAP_RESIDUAL_LATTICE: a conjugate of norm at least 1  *)
(* (BEAL_HOUSE_EXISTS_CONJUGATE_ONE_LE_NORM), its complex conjugate, norm z  *)
(* <= abs (Re z) + abs (Im z); BEAL_STAP_RESIDUAL_INJECT: induction on the   *)
(* rank, the conditions BEAL_STAP_RESIDUAL_DIAG and BEAL_STAP_RESIDUAL_TRI,  *)
(* BEAL_STAP_RESIDUAL_LATTICE, two reals with the same floor;                *)
(* BEAL_STAP_RESIDUAL_RECOVER: BEAL_PC_WORLD_AT_PI twice,                    *)
(* BEAL_PC_WORLD_AT_COOL, BEAL_PC_WORLD_AT_OF_FACTORS and                    *)
(* BEAL_STAP_RESIDUAL_INJECT.                                                *)
(* Inputs: Beal/beal_sector_tap_sweep_definitions.ml, Beal/beal_lib_house.ml *)
(* (BEAL_HOUSE_EXISTS_CONJUGATE_ONE_LE_NORM).                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sector_tap_sweep_definitions.ml";;
needs "Beal/beal_lib_house.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The residual value and its code.                                          *)
(* ------------------------------------------------------------------------- *)

(* The residual value *)
let beal_stap_residual_value = new_definition
 `beal_stap_residual_value (k:K ring) (A:M->bool) (B:M->M->K)
                           (r:(M->num)#((K->complex)->M->M->complex))
                           (a:M) (sg:K->complex) (y:M->K) =
    vsum A (\b. beal_stap_residual_lo r sg a b *
                sg (ring_sum k A (\c. ring_mul k (B b c) (y c))))`;;

let BEAL_STAP_RESIDUAL_VALUE_EQ_SUM = prove
 (`!(k:K ring) (A:M->bool) B r a sg y.
        number_field k /\ FINITE A /\
        (!b c. b IN A /\ c IN A
               ==> B b c IN ring_carrier (ring_of_integers k)) /\
        (!b. b IN A ==> y b IN ring_carrier (ring_of_integers k)) /\
        ring_homomorphism (k,complex_ring) sg
        ==> beal_stap_residual_value k A B r a sg y =
            vsum A (\b. vsum A (\c. beal_stap_residual_lo r sg a c *
                                    sg (B c b)) *
                        sg (y b))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_stap_residual_value] THEN
  SUBGOAL_THEN
   `!b. b IN A
        ==> sg (ring_sum k A (\c. ring_mul (k:K ring) ((B:M->M->K) b c) (y c))) =
            vsum A (\c. (sg:K->complex) (B b c) * sg (y c))`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:M` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`\c:M. ring_mul (k:K ring) ((B:M->M->K) b c) (y c)`; `A:M->bool`] o
     MATCH_MP (INST_TYPE [`:K`,`:A`; `:complex`,`:B`; `:M`,`:K`]
                 RING_HOMOMORPHISM_SUM)) THEN
    ASM_SMT_TAC[RING_MUL; COMPLEX_RING_SUM; o_DEF; VSUM_EQ; RING_HOMOMORPHISM_MUL;
      COMPLEX_RING_CLAUSES; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum A (\b:M. vsum A (\c:M. beal_stap_residual_lo r sg a b *
                                (sg:K->complex) ((B:M->M->K) b c) *
                                sg ((y:M->K) c)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[VSUM_EQ; VSUM_COMPLEX_LMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(b:M) (c:M). beal_stap_residual_lo r sg a b *
                   (sg:K->complex) ((B:M->M->K) b c) * sg ((y:M->K) c)`;
    `A:M->bool`; `A:M->bool`] VSUM_SWAP) THEN
  ASM_SMT_TAC[VSUM_EQ; VSUM_COMPLEX_RMUL; COMPLEX_MUL_ASSOC]);;

(* The code: the integer sent at each embedding *)
let beal_stap_residual_code = new_definition
 `beal_stap_residual_code (k:K ring) (A:M->bool) (B:M->M->K)
                          (r:(M->num)#((K->complex)->M->M->complex))
                          (a:M) (sg:K->complex) (y:M->K) =
    int_of_real(floor(Re(beal_stap_residual_value k A B r a sg y) +
                      Im(beal_stap_residual_value k A B r a sg y)))`;;

(* ------------------------------------------------------------------------- *)
(* The codes of the rows at least as deep determine a row.                   *)
(* ------------------------------------------------------------------------- *)

(* An integer of k all of whose conjugates z have |Re z + Im z| < 1 is zero *)
let BEAL_STAP_RESIDUAL_LATTICE = prove
 (`!(k:K ring) x.
        number_field k /\ x IN ring_carrier (ring_of_integers k) /\
        (!sg. sg IN complex_embeddings k
              ==> abs(Re(sg x) + Im(sg x)) < &1)
        ==> x = ring_0 k`,
  ASM_SMT_TAC[BEAL_HOUSE_EXISTS_CONJUGATE_ONE_LE_NORM; RING_OF_INTEGERS_SUBSET;
    COMPLEX_EMBEDDINGS_CNJ; RESTRICTION; o_THM; RE_CNJ; IM_CNJ; COMPLEX_NORM_LE_RE_IM]);;

let BEAL_STAP_RESIDUAL_INJECT = prove
 (`!(k:K ring) (A:M->bool) B h w len r y z (d:real) a.
        number_field k /\ FINITE A /\
        (!b c. b IN A /\ c IN A
               ==> B b c IN ring_carrier (ring_of_integers k)) /\
        beal_stap_residual k A B h w len r /\
        (!b. b IN A ==> y b IN ring_carrier (ring_of_integers k)) /\
        (!b. b IN A ==> z b IN ring_carrier (ring_of_integers k)) /\
        (!b sg. b IN A /\ d <= h b /\ sg IN complex_embeddings k
                ==> beal_stap_residual_code k A B r b sg y =
                    beal_stap_residual_code k A B r b sg z) /\
        a IN A /\ d <= h a
        ==> ring_sum k A (\c. ring_mul k (B a c) (y c)) =
            ring_sum k A (\c. ring_mul k (B a c) (z c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(v:M->K) b.
        (!c. c IN A ==> v c IN ring_carrier (ring_of_integers k)) /\ b IN A
        ==> ring_sum k A (\c. ring_mul (k:K ring) ((B:M->M->K) b c) (v c)) IN
            ring_carrier (ring_of_integers k)`
  (LABEL_TAC "rows") THENL
   [ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_MUL; RING_OF_INTEGERS; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n b. b IN A /\ d <= (h:M->real) b /\
          beal_stap_residual_rank
            (r:(M->num)#((K->complex)->M->M->complex)) b = n
          ==> ring_sum k A (\c. ring_mul (k:K ring) ((B:M->M->K) b c) (y c)) =
              ring_sum k A (\c. ring_mul k (B b c) (z c))`
   (fun th -> MATCH_MP_TAC th THEN
              EXISTS_TAC
               `beal_stap_residual_rank
                  (r:(M->num)#((K->complex)->M->M->complex)) a` THEN
              ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `b:M` THEN STRIP_TAC THEN
  REMOVE_THEN "rows" (fun th ->
    MP_TAC(ISPECL [`y:M->K`; `b:M`] th) THEN
    MP_TAC(ISPECL [`z:M->K`; `b:M`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `u = ring_sum k A (\c. ring_mul (k:K ring) ((B:M->M->K) b c) (y c))` THEN
  ABBREV_TAC
   `u' = ring_sum k A (\c. ring_mul (k:K ring) ((B:M->M->K) b c) (z c))` THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUB_EQ_0; RING_OF_INTEGERS] THEN
  MATCH_MP_TAC BEAL_STAP_RESIDUAL_LATTICE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:K ring)`; `u:K`; `u':K`] RING_SUB) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:K ring,complex_ring) sg` ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:K->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sg:K->complex) (ring_sub k u u') = sg u - sg u'`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; ring_sub; COMPLEX_RING_CLAUSES; complex_sub;
      RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_stap_residual_value (k:K ring) (A:M->bool) B r b sg y -
    beal_stap_residual_value k A B r b sg z = (sg:K->complex) u - sg u'`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_stap_residual_value; GSYM VSUM_SUB] THEN
    TRANS_TAC EQ_TRANS
     `vsum A (\b':M. if b' = b then (sg:K->complex) u - sg u' else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b':M` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [ASM_SIMP_TAC[BEAL_STAP_RESIDUAL_DIAG; COMPLEX_MUL_LID];
        ALL_TAC] THEN
      ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_REFL; COMPLEX_VEC_0;
        BEAL_STAP_RESIDUAL_TRI];
      ASM_REWRITE_TAC[VSUM_DELTA]];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_stap_residual_code; REAL_OF_INT_OF_REAL; FLOOR; RE_SUB; IM_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Recovery.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* Literal taps on codes recover literal taps on rows, at the same depths *)
let BEAL_STAP_RESIDUAL_RECOVER = prove
 (`!(L:beal_series) (k:K ring) (A:M->bool) B h w len r W
    (y:I->beal_pc_samples->M->K) a.
        beal_pc_series L /\ number_field k /\ beal_pc_world L W /\
        FINITE A /\
        (!b c. b IN A /\ c IN A
               ==> B b c IN ring_carrier (ring_of_integers k)) /\
        beal_stap_residual k A B h w len r /\
        (!i v b. b IN A ==> y i v b IN ring_carrier (ring_of_integers k)) /\
        (!b sg. b IN A /\ sg IN complex_embeddings k
                ==> beal_pc_world_at L W (beal_cone_up (h b))
                      (\i v. beal_stap_residual_code k A B r b sg (y i v))) /\
        a IN A
        ==> beal_pc_world_at L W (beal_cone_up (h a))
              (\i v. ring_sum k A (\c. ring_mul k (B a c) (y i v c)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `J1 = {b:M | b IN A /\ (h:M->real) a <= h b}` THEN
  SUBGOAL_THEN `FINITE (J1:M->bool) /\ (!b:M. b IN J1 <=> b IN A /\ (h:M->real) a <= h b)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J1" THEN ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  MATCH_MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `beal_cone_up ((h:M->real) a)`;
    `\(i:I) (v:beal_pc_samples).
        RESTRICTION J1
          (\b:M. RESTRICTION (complex_embeddings (k:K ring))
                   (\sg. beal_stap_residual_code k A B r b sg
                           ((y:I->beal_pc_samples->M->K) i v)))`]
   BEAL_PC_WORLD_AT_OF_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PC_WORLD_AT_PI] THEN
    ASM_SMT_TAC[BEAL_PC_WORLD_AT_COOL; BEAL_CONE_TEMP_UP];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
    REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`v:beal_pc_samples`; `v':beal_pc_samples`] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC BEAL_STAP_RESIDUAL_INJECT THEN MAP_EVERY EXISTS_TAC [`h:M->real`;
      `w:M->real`; `len:(K->complex)->M->real`;
      `r:(M->num)#((K->complex)->M->M->complex)`; `(h:M->real) a`] THEN
    ASM_SIMP_TAC[ETA_AX; REAL_LE_REFL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `b:M` o check (is_eq o concl)) THEN
    ASM_SMT_TAC[RESTRICTION]]);;

type_invention_error := false;;
