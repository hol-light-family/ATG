(* ========================================================================= *)
(* Two matrix ranks of the same tail tensor (section 12.1 of the abc paper,  *)
(* the paragraphs Horizontal rank and Vertical rank). The horizontal         *)
(* flattening (left column to right column) of the error array has low rank  *)
(* by the common-kernel splitting (ABC_COST_RANK_HCUT_TAIL); the vertical    *)
(* flattening (bottom row to top row) has rank at most                       *)
(* CARD labs * CARD As EXP n * CARD Cs EXP n, independently of D and vs      *)
(* (ABC_COST_RANK_VCUT_TAIL).                                                *)
(*                                                                           *)
(*   abc_cost_hcut Z                     the horizontal flattening of Z      *)
(*   abc_cost_vcut Z                     the vertical flattening of Z        *)
(*                                                                           *)
(* Encoding (as in ABC/abc_cost_tail.ml, ABC/abc_cost_tail_stack_rank.ml,    *)
(* ABC/abc_transport_core.ml, Tensor/tr_matrix_approx_defs.ml).              *)
(* - Z:idx->A is a tensor on the codes ixpair a (ixpair l (ixpair m t));     *)
(*   abc_cost_hcut Z (rows the pairs of m and t, columns the pairs of a and  *)
(*   l) and abc_cost_vcut Z (rows the pairs of l and m, columns the pairs    *)
(*   of a and t) are matrices indexed by HOL pairs of codes (rows and        *)
(*   columns idx#idx), defined at every pair.                                *)
(* - The tail tensor (ABC/abc_cost_tail.ml) is on the format                 *)
(*   abc_cost_tail_idx n labs D bs vs, so the horizontal flattening has      *)
(*   rows (labs x ixpow D n) CROSS ixpow vs n and columns                    *)
(*   ixpow bs n CROSS ixpow D n, the vertical flattening rows                *)
(*   ixpow D n CROSS (labs x ixpow D n) and columns                          *)
(*   ixpow bs n CROSS ixpow vs n; the formats are FINITE; m and l map D      *)
(*   into As, Cs; the entries of R, f, g are in the carrier; field r.        *)
(* - The discrepancy is abc_transport_discrepancy                            *)
(*   (ABC/abc_transport_core.ml) of \x. f (m x) and \y. g i j (l y), a       *)
(*   matrix with rows D CROSS vs and columns D CROSS bs. The bounds are      *)
(*   written with CARD (D CROSS bs) and with                                 *)
(*   CARD labs * CARD As EXP n * CARD Cs EXP n.                              *)
(* - ABC_COST_TAIL_CUTS_ROWS_LEMMA is the lemma for                          *)
(*   ABC_COST_RANK_VCUT_TAIL.                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_tail_stack_rank.ml";;
needs "ABC/abc_transport_core.ml";;
needs "Tensor/tr_matrix_approx_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_cost_hcut = new_definition
 `abc_cost_hcut (Z:idx->A) =
    \(mt:idx#idx) (al:idx#idx).
       Z (ixpair (FST al) (ixpair (SND al) (ixpair (FST mt) (SND mt))))`;;

let abc_cost_vcut = new_definition
 `abc_cost_vcut (Z:idx->A) =
    \(lm:idx#idx) (atp:idx#idx).
       Z (ixpair (FST atp) (ixpair (FST lm) (ixpair (SND lm) (SND atp))))`;;

let ABC_COST_TAIL_CUTS_SPLIT_CONG_LEMMA = prove
 (`!(r:A ring) (labs:I->bool) (Y:K->bool) (X:L->bool) n lam kappa B
    Delta Delta'.
        (!i j y x. i IN labs /\ j < n /\ y IN Y /\ x IN X
                   ==> Delta i j y x = Delta' i j y x) /\
        abc_cost_has_split r labs Y X n lam kappa B Delta
        ==> abc_cost_has_split r labs Y X n lam kappa B Delta'`,
  REWRITE_TAC[abc_cost_has_split] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_SMT_TAC[]);;

let ABC_COST_TAIL_CUTS_TAIL_CONG_LEMMA = prove
 (`!(r:A ring) n (vs:K->bool) (bs:L->bool) beta f f' g g'.
        (!j. j < n ==> f j = f' j /\ g j = g' j)
        ==> abc_cost_tail r n vs bs beta f g =
            abc_cost_tail r n vs bs beta f' g'`,
  MATCH_ACCEPT_TAC ABC_COST_RESTORE_TAIL_CONG_LEMMA);;

let ABC_COST_TAIL_CUTS_ROWS_LEMMA = prove
 (`!(r:A ring) (Sr:K->bool) (Tc:L->bool) (Uw:M->bool) (Z:K->L->A) rr s YY.
        FINITE Uw /\
        (!x. x IN Sr ==> s x IN Uw /\ rr x IN ring_carrier r) /\
        (!u y. u IN Uw /\ y IN Tc ==> YY u y IN ring_carrier r) /\
        (!x y. x IN Sr /\ y IN Tc ==> Z x y = ring_mul r (rr x) (YY (s x) y))
        ==> tr_matrix_approx_low_rank r Sr Tc (&(CARD Uw)) Z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_matrix_approx_low_rank] THEN
  MP_TAC(ISPECL [`r:A ring`; `Uw:M->bool`; `Tc:L->bool`;
                 `RESTRICTION (Uw:M->bool) (\u. RESTRICTION (Tc:L->bool)
                    (\y. (YY:M->L->A) u y))`]
    TR_MATRIX_APPROX_LOW_RANK_HEIGHT) THEN
  ASM_SIMP_TAC[RMATRIX_RESTRICTION; tr_matrix_approx_low_rank; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`d:num`;
    `rmatrix_mul (r:A ring) (Sr:K->bool) (Uw:M->bool) {k | k < d}
       (RESTRICTION Sr (\x. RESTRICTION Uw
          (\u. if (s:K->M) x = u then (rr:K->A) x else ring_0 r)))
       (b:M->num->A)`;
    `c:num->L->A`] THEN
  ASM_REWRITE_TAC[RMATRIX_MUL] THEN REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (rand o rand) RMATRIX_MUL_ASSOC
                            (rator(rator(rand w))))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; RMATRIX_RESTRICTION] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  W(fun (asl,w) ->
     let f = rand(rand w) and v = rand(rator(rand w)) in
     MP_TAC(ISPECL [`r:A ring`; f; `{(s:K->M) i}`; v] RING_SUM_SUPERSET)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SING_SUBSET; IN_SING; RESTRICTION] THEN ASM_SMT_TAC[RING_MUL_LZERO; RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_SING; RESTRICTION; RING_MUL; RING_SUM] THEN
  AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(s:K->M) i`; `j:L`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> t = `YY:M->L->A`)) (concl th) &&
    can (find_term (fun t -> t = `b:M->num->A`)) (concl th))) THEN
  ASM_SIMP_TAC[RESTRICTION; RMATRIX_MUL_COMPONENT]);;

let ABC_COST_TAIL_CUTS_IXAPP_LEMMA = prove
 (`!X m w i. w IN ixpow X m /\ i < m ==> ixapp {i | i < m} w i IN X`,
  MATCH_ACCEPT_TAC TR_BASIC_IXAPP_IN_IXPOW);;

let ABC_COST_RANK_HCUT_TAIL = prove
 (`!(r:A ring) n (labs:idx->bool) (D:idx->bool) (bs:idx->bool)
    (vs:idx->bool) (As:idx->bool) (Cs:idx->bool) beta m l R f g
    lam kappa B rho.
        field r /\ FINITE labs /\ FINITE D /\ FINITE bs /\ FINITE vs /\
        (!x. x IN D ==> m x IN As /\ l x IN Cs) /\
        (!i j y x. i IN labs /\ j < n /\ y IN D /\ x IN D
                   ==> R i j y x IN ring_carrier r) /\
        (!a. a IN As ==> f a IN rmatrix r vs bs) /\
        (!i j c. i IN labs /\ j < n /\ c IN Cs
                 ==> g i j c IN rmatrix r vs bs) /\
        --lam * B <= &0 /\ --kappa * B <= &0 /\ &2 * rho <= beta * &n /\
        &(CARD labs) * exp(rho * (--kappa * B)) <= exp(rho * (--lam * B)) /\
        abc_cost_has_split r labs (D CROSS vs) (D CROSS bs) n lam kappa B
          (\i j. abc_transport_discrepancy r (\x. f (m x)) (\y. g i j (l y))
                   (R i j))
        ==> tr_matrix_approx_low_rank r
              (ixprod labs (ixpow D n) CROSS ixpow vs n)
              (ixpow bs n CROSS ixpow D n)
              (exp(&2 * &n + rho * (--lam * B)) * &(CARD (D CROSS bs)) pow n)
              (abc_cost_hcut (abc_cost_tail_tensor r n vs bs beta m l R f g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `labs:idx->bool`; `(D:idx->bool) CROSS (vs:idx->bool)`;
    `(D:idx->bool) CROSS (bs:idx->bool)`; `n:num`; `beta:real`; `lam:real`;
    `kappa:real`; `B:real`; `rho:real`;
    `\i j (yv:idx#idx) (xa:idx#idx).
       ring_mul (r:A ring) ((R:idx->num->idx->idx->A) i j (FST yv) (FST xa))
         ((f:idx->idx->idx->A) ((m:idx->idx) (FST xa)) (SND yv) (SND xa))`;
    `\i j (yv:idx#idx) (xa:idx#idx).
       ring_mul (r:A ring) ((R:idx->num->idx->idx->A) i j (FST yv) (FST xa))
         ((g:idx->num->idx->idx->idx->A) i j ((l:idx->idx) (FST yv))
            (SND yv) (SND xa))`]
   ABC_COST_HAS_SPLIT_RANK_STACK_TAIL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS] THEN CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[RMATRIX_ENTRY];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
        ABC_COST_TAIL_CUTS_SPLIT_CONG_LEMMA)) THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; abc_transport_discrepancy] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB_LDISTRIB THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[RMATRIX_ENTRY]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`ixprod (labs:idx->bool) (ixpow (D:idx->bool) n) CROSS
     ixpow (vs:idx->bool) n`;
    `ixpow (bs:idx->bool) n CROSS ixpow (D:idx->bool) n`;
    `\p:idx#idx. (ixfst (FST p),
                  RESTRICTION {j | j < (n:num)}
                    (\j. (ixapp {j | j < n} (ixsnd (FST p)) j,
                          ixapp {j | j < n} (SND p) j)))`;
    `\q:idx#idx. RESTRICTION {j | j < (n:num)}
                   (\j. (ixapp {j | j < n} (SND q) j,
                         ixapp {j | j < n} (FST q) j))`] o
   MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] TR_MATRIX_APPROX_LOW_RANK_SUBMATRIX) o
   BETA_RULE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; IMP_CONJ; RIGHT_FORALL_IMP_THM;
      TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; RESTRICTION_IN_CARTESIAN_PRODUCT;
      IN_ELIM_THM; ABC_COST_TAIL_CUTS_IXAPP_LEMMA];
    ALL_TAC] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ABC_COST_STACK_RANK_EQ_LEMMA) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    TR_BASIC_FORALL_IN_IXPROD] THEN
   MAP_EVERY (fun v -> X_GEN_TAC v THEN DISCH_TAC)
     [`i:idx`; `yw:idx`; `v:idx`; `a:idx`; `xw:idx`] THEN
   ASM_SIMP_TAC[RMATRIX_REINDEX_COMPONENT; IN_CROSS; TR_BASIC_IXPAIR_IN_IXPROD; abc_cost_hcut;
     abc_cost_vcat; TR_BASIC_IXPAIR; ABC_COST_TAIL_TENSOR_APPLY; abc_cost_tail;
     RMATRIX_SUM_COMPONENT; TR_MATRIX_APPROX_PI_KRONECKER_APPLY; ABC_COST_TAIL_WORD;
     RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM; ABC_COST_TAIL_CUTS_IXAPP_LEMMA] THEN
    SUBGOAL_THEN
   `!j. j < n
        ==> (R:idx->num->idx->idx->A) i j (ixapp {j | j < n} yw j)
              (ixapp {j | j < n} xw j) IN ring_carrier r /\
            (f:idx->idx->idx->A) ((m:idx->idx) (ixapp {j | j < n} xw j))
              (ixapp {j | j < n} v j) (ixapp {j | j < n} a j)
            IN ring_carrier r /\
            (g:idx->num->idx->idx->idx->A) i j ((l:idx->idx) (ixapp {j | j < n} yw j))
              (ixapp {j | j < n} v j) (ixapp {j | j < n} a j)
            IN ring_carrier r /\
            ixapp {j | j < n} yw j IN (D:idx->bool) /\
            ixapp {j | j < n} xw j IN D /\
            ixapp {j | j < n} v j IN (vs:idx->bool) /\
            ixapp {j | j < n} a j IN (bs:idx->bool)`
   ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABC_COST_TAIL_CUTS_IXAPP_LEMMA] THEN
    CONJ_TAC THEN MATCH_MP_TAC RMATRIX_ENTRY THEN
    MAP_EVERY EXISTS_TAC [`vs:idx->bool`; `bs:idx->bool`] THEN
    ASM_SIMP_TAC[ABC_COST_TAIL_CUTS_IXAPP_LEMMA];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_PRODUCT] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{J | J SUBSET {j:num | j < n}}` THEN
    ASM_SIMP_TAC[FINITE_POWERSET; FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `J:num->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_PRODUCT_MUL o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[abc_cost_tail_word; RESTRICTION; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RMATRIX_SUB_COMPONENT; RING_SUB];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[abc_cost_tail_word; RESTRICTION; IN_ELIM_THM] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[RMATRIX_SUB_COMPONENT; IN_CROSS; RING_SUB_LDISTRIB]);;

let ABC_COST_RANK_VCUT_TAIL = prove
 (`!(r:A ring) n (labs:idx->bool) (D:idx->bool) (bs:idx->bool)
    (vs:idx->bool) (As:idx->bool) (Cs:idx->bool) beta m l R f g.
        field r /\ FINITE labs /\ FINITE D /\ FINITE bs /\ FINITE vs /\
        FINITE As /\ FINITE Cs /\
        (!x. x IN D ==> m x IN As /\ l x IN Cs) /\
        (!i j y x. i IN labs /\ j < n /\ y IN D /\ x IN D
                   ==> R i j y x IN ring_carrier r) /\
        (!a. a IN As ==> f a IN rmatrix r vs bs) /\
        (!i j c. i IN labs /\ j < n /\ c IN Cs ==> g i j c IN rmatrix r vs bs)
        ==> tr_matrix_approx_low_rank r
              (ixpow D n CROSS ixprod labs (ixpow D n))
              (ixpow bs n CROSS ixpow vs n)
              (&(CARD labs * CARD As EXP n * CARD Cs EXP n))
              (abc_cost_vcut (abc_cost_tail_tensor r n vs bs beta m l R f g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD (labs:idx->bool) * CARD (As:idx->bool) EXP n * CARD (Cs:idx->bool) EXP n =
    CARD (labs CROSS (ixpow As n CROSS ixpow Cs n))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CARD_CROSS; TR_BASIC_CARD_IXPOW; FINITE_CROSS;
                 TR_BASIC_FINITE_IXPOW];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_COST_TAIL_CUTS_ROWS_LEMMA THEN
  EXISTS_TAC
   `\p:idx#idx. ring_product (r:A ring) {j | j < (n:num)}
      (\j. (R:idx->num->idx->idx->A) (ixfst (SND p)) j
             (ixapp {j | j < n} (ixsnd (SND p)) j)
             (ixapp {j | j < n} (FST p) j))` THEN
  EXISTS_TAC
   `\p:idx#idx. (ixfst (SND p),
                 (ixfun {j | j < (n:num)} (\j. (m:idx->idx) (ixapp {j | j < n} (FST p) j)),
                  ixfun {j | j < n}
                    (\j. (l:idx->idx) (ixapp {j | j < n} (ixsnd (SND p)) j))))` THEN
  EXISTS_TAC
   `\u:idx#(idx#idx) y:idx#idx.
      abc_cost_tail (r:A ring) (n:num) (vs:idx->bool) (bs:idx->bool) beta
        (\j. (f:idx->idx->idx->A) (ixapp {j | j < n} (FST (SND u)) j))
        (\j. (g:idx->num->idx->idx->idx->A) (FST u) j
               (ixapp {j | j < n} (SND (SND u)) j))
        (abc_cost_tail_word n (SND y)) (abc_cost_tail_word n (FST y))` THEN
  ASM_SIMP_TAC[FINITE_CROSS; TR_BASIC_FINITE_IXPOW] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; RING_PRODUCT; TR_BASIC_IXFUN_IN_IXPOW; IMP_CONJ;
      RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
      TR_BASIC_IXAPP_IN_IXPOW];
    (REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT STRIP_TAC THEN
   ASM_SIMP_TAC[abc_cost_tail; RMATRIX_SUM_COMPONENT; RING_SUM; ABC_COST_TAIL_WORD]);
    (REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IMP_CONJ; RIGHT_FORALL_IMP_THM;
       TR_BASIC_FORALL_IN_IXPROD] THEN
   MAP_EVERY (fun v -> X_GEN_TAC v THEN DISCH_TAC)
     [`xw:idx`; `i:idx`; `yw:idx`] THEN
   REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
   REWRITE_TAC[abc_cost_vcut; ABC_COST_TAIL_TENSOR_APPLY; TR_BASIC_IXPAIR] THEN
   REPEAT STRIP_TAC THEN
   AP_TERM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN
   MATCH_MP_TAC ABC_COST_TAIL_CUTS_TAIL_CONG_LEMMA THEN
   SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM])]);;
