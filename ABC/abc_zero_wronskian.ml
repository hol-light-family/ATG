(* ========================================================================= *)
(* A Wronskian over an integral domain, for the elimination step of the      *)
(* high-index projection (no characteristic hypothesis). If the square       *)
(* determinant of consecutive derivative rows vanishes, all derivative rows  *)
(* have a common nonzero annihilator (ABC_ZERO_WRONSKIAN_KERNEL); a          *)
(* derivation killing all entries kills the determinant                      *)
(* (ABC_ZERO_KILLED_DET, by Jacobi's formula); and low iterates of a         *)
(* derivation D eliminate a high iterate Q = D^p on an input of bounded      *)
(* nilpotence order for Q: the Wronskian of the Q^j f is nonzero and killed  *)
(* by Q (ABC_ZERO_WRONSKIAN_KILL).                                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The ring is s:A ring with integral_domain s. Derivations are functions  *)
(*   dd:A->A with abc_zero_derivation s dd (ABC/abc_zero_root.ml: carrier,   *)
(*   additivity, Leibniz rule). No base ring is given and no linearity of    *)
(*   the derivations is assumed: the statements hold for every such          *)
(*   function.                                                               *)
(* - The indices are the numbers below n; a row v i is a function num->A     *)
(*   whose values below n are in the carrier; the dot product of v i and x   *)
(*   is the ring_sum over the j < n of v i j x j. The matrix of the rows is  *)
(*   v itself, with determinant ring_det s (the set of the i < n) v of       *)
(*   Library/ring_det.ml. A nonzero vector x has some x j nonzero, j < n.    *)
(* - ABC_ZERO_KILLED_DET: a matrix over a finite index set t whose entries   *)
(*   on t are in the carrier (it need not be extensional as in               *)
(*   Library/rmatrix.ml).                                                    *)
(* - ABC_ZERO_WRONSKIAN_KILL: the equality of ITER p dd and qq is required   *)
(*   on the carrier only; the Wronskian is written out.                      *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/oai_linear_algebra_determinant_jacobi.ml";;
needs "ABC/abc_zero_root.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Kernels over a domain and Leibniz rules (internal lemmas).                *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_WRONSKIAN_FRACTIONS_KERNEL = prove
 (`!(s:A ring) (kf:B ring) (u:A->B) (t:K->bool) (m:K->K->A).
        field_of_fractions(s,kf) u /\ FINITE t /\
        (!i j. i IN t /\ j IN t ==> m i j IN ring_carrier s) /\
        ring_det s t m = ring_0 s
        ==> ?x. (!j. j IN t ==> x j IN ring_carrier s) /\
                (?j. j IN t /\ ~(x j = ring_0 s)) /\
                (!i. i IN t
                     ==> ring_sum s t (\j. ring_mul s (m i j) (x j)) =
                         ring_0 s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier s ==> (u:A->B) x IN ring_carrier kf`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:B ring`; `t:K->bool`;
                 `\i j. (u:A->B)((m:K->K->A) i j)`]
    RING_DET_EQ_0_COLUMNS) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`s:A ring`; `kf:B ring`; `u:A->B`; `t:K->bool`;
                 `m:K->K->A`] RING_DET_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:K->B` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `j0:K` STRIP_ASSUME_TAC)
                     ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`s:A ring`; `kf:B ring`; `u:A->B`; `c:K->B`; `t:K->bool`]
    FRACTION_FIELD_COMMON_DENOMINATOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])))) THEN
  DISCH_THEN(X_CHOOSE_TAC `aa:K->A`) THEN
  EXISTS_TAC `aa:K->A` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; INTEGRAL_DOMAIN_MUL_EQ_0;
      FIELD_IMP_INTEGRAL_DOMAIN; RING_MONOMORPHISM_EQ_0];
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MONOMORPHISM_EQ_0; RING_SUM] THEN
    MP_TAC(ISPECL [`s:A ring`; `kf:B ring`; `u:A->B`; `t:K->bool`;
                   `(m:K->K->A) i`; `aa:K->A`] RING_HOMOMORPHISM_SUM_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum kf t
        (\j. ring_mul kf ((u:A->B) b)
               (ring_mul kf (u((m:K->K->A) i j)) ((c:K->B) j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(u:A->B)((aa:K->A) j) = ring_mul kf (u b) ((c:K->B) j)`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      RING_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ASM_SMT_TAC[RING_MUL; RING_MUL_RZERO]]);;

let ABC_ZERO_WRONSKIAN_DOMAIN_KERNEL = prove
 (`!(s:A ring) (t:K->bool) (m:K->K->A).
        integral_domain s /\ FINITE t /\
        (!i j. i IN t /\ j IN t ==> m i j IN ring_carrier s) /\
        ring_det s t m = ring_0 s
        ==> ?x. (!j. j IN t ==> x j IN ring_carrier s) /\
                (?j. j IN t /\ ~(x j = ring_0 s)) /\
                (!i. i IN t
                     ==> ring_sum s t (\j. ring_mul s (m i j) (x j)) =
                         ring_0 s)`,
  ASM_SMT_TAC[ABC_ZERO_WRONSKIAN_FRACTIONS_KERNEL;
    FIELD_OF_FRACTIONS_FRACTION_RING]);;

let ABC_ZERO_WRONSKIAN_DERIV_0 = prove
 (`!(s:A ring) dd. abc_zero_derivation s dd ==> dd(ring_0 s) = ring_0 s`,
  REWRITE_TAC[abc_zero_derivation] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A ring`; `dd:A->A`]
    OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_CONST) THEN
  ASM_SIMP_TAC[]);;

let ABC_ZERO_WRONSKIAN_DERIV_SUM = prove
 (`!(s:A ring) dd (t:K->bool) g.
        abc_zero_derivation s dd /\ FINITE t /\
        (!x. x IN t ==> g x IN ring_carrier s)
        ==> dd(ring_sum s t g) = ring_sum s t (\x. dd(g x))`,
  ASM_SMT_TAC[abc_zero_derivation;
    OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_SUM]);;

let ABC_ZERO_WRONSKIAN_LEIB = prove
 (`!(s:A ring) dd n (a:num->A) (b:num->A) (a':num->A).
        abc_zero_derivation s dd /\
        (!j. j < n ==> a j IN ring_carrier s /\ b j IN ring_carrier s /\
                       dd(a j) = a' j)
        ==> dd(ring_sum s {j | j < n} (\j. ring_mul s (a j) (b j))) =
            ring_add s
             (ring_sum s {j | j < n} (\j. ring_mul s (a j) (dd(b j))))
             (ring_sum s {j | j < n} (\j. ring_mul s (a' j) (b j)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_zero_derivation]) THEN
  MP_TAC(ISPECL [`s:A ring`; `dd:A->A`; `{j:num | j < n}`;
                 `\j. ring_mul s ((a:num->A) j) ((b:num->A) j)`]
    ABC_ZERO_WRONSKIAN_DERIV_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:A ring`;
                 `\j. ring_mul s ((a:num->A) j) ((dd:A->A)((b:num->A) j))`;
                 `\j. ring_mul s ((a':num->A) j) ((b:num->A) j)`;
                 `{j:num | j < n}`] RING_SUM_ADD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG_LT; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* A vanishing Wronskian gives a common annihilator of all derivative rows.  *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_WRONSKIAN_KERNEL = prove
 (`!(s:A ring) (dd:A->A) n (v:num->num->A).
        integral_domain s /\ abc_zero_derivation s dd /\
        (!i j. j < n ==> v i j IN ring_carrier s) /\
        (!i j. j < n ==> dd(v i j) = v (i + 1) j) /\
        ring_det s {i | i < n} v = ring_0 s
        ==> ?x. (!j. j < n ==> x j IN ring_carrier s) /\
                (?j. j < n /\ ~(x j = ring_0 s)) /\
                !i. ring_sum s {j | j < n} (\j. ring_mul s (v i j) (x j)) =
                    ring_0 s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_zero_derivation]) THEN
  MP_TAC(ISPECL [`s:A ring`; `{i:num | i < n}`; `\i j. (v:num->num->A) j i`]
    ABC_ZERO_WRONSKIAN_DOMAIN_KERNEL) THEN
  ASM_SIMP_TAC[RING_DET_TRANSP; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC)
                     ASSUME_TAC))) THEN
  MP_TAC(SPEC `\i. i < n /\ ~((y:num->A) i = ring_0 s)` num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `k:num`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "max")))] THEN
  SUBGOAL_THEN
   `!x:num->A.
       (!j. j < n ==> x j IN ring_carrier s) /\
       (!i. i < k
            ==> ring_sum s {j | j < n}
                  (\j. ring_mul s ((v:num->num->A) i j) (x j)) = ring_0 s)
       ==> ring_sum s {j | j < n} (\j. ring_mul s (v k j) (x j)) = ring_0 s`
  (LABEL_TAC "dep") THENL
   [X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul s ((y:num->A) k)
        (ring_sum s {j | j < n}
          (\j. ring_mul s ((v:num->num->A) k j) ((x:num->A) j))) =
      ring_0 s`
    MP_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUM]] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum s {i | i < n}
        (\i. ring_mul s ((y:num->A) i)
               (ring_sum s {j | j < n}
                 (\j. ring_mul s ((v:num->num->A) i j) ((x:num->A) j))))` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum s {i | i < n}
          (\i. if i = k
               then ring_mul s ((y:num->A) k)
                      (ring_sum s {j | j < n}
                        (\j. ring_mul s ((v:num->num->A) k j) ((x:num->A) j)))
               else ring_0 s)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_MUL; RING_SUM];
        ALL_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `i < k` THENL
       [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_MUL_LZERO; RING_SUM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum s {j | j < n}
        (\j. ring_mul s
               (ring_sum s {i | i < n}
                  (\i. ring_mul s ((v:num->num->A) i j) ((y:num->A) i)))
               ((x:num->A) j))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[RING_SUM_EQ_0; RING_MUL_LZERO]] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum s {i | i < n}
        (\i. ring_sum s {j | j < n}
              (\j. ring_mul s ((y:num->A) i)
                     (ring_mul s ((v:num->num->A) i j) ((x:num->A) j))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; RING_SUM_LMUL;
        FINITE_NUMSEG_LT; RING_MUL];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum s {i | i < n}
        (\i. ring_mul s (ring_mul s ((v:num->num->A) i j) ((y:num->A) i))
                        ((x:num->A) j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      W(MATCH_MP_TAC o RING_RULE o snd) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_SUM_RMUL; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:num->A.
       (!j. j < n ==> x j IN ring_carrier s) /\
       (!i. i <= k
            ==> ring_sum s {j | j < n}
                  (\j. ring_mul s ((v:num->num->A) i j) (x j)) = ring_0 s)
       ==> (!i. i <= k
                ==> ring_sum s {j | j < n}
                      (\j. ring_mul s (v i j) ((dd:A->A)(x j))) = ring_0 s)`
  (LABEL_TAC "stable") THENL
   [X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i < k
          ==> ring_sum s {j | j < n}
                (\j. ring_mul s ((v:num->num->A) i j) ((dd:A->A)((x:num->A)
                  j))) =
              ring_0 s`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `i <= k /\ i + 1 <= k` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `i < k` THEN ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`s:A ring`; `dd:A->A`; `n:num`;
                     `(v:num->num->A) i`; `x:num->A`;
                     `(v:num->num->A)(i + 1)`] ABC_ZERO_WRONSKIAN_LEIB) THEN
      ASM_SIMP_TAC[ABC_ZERO_WRONSKIAN_DERIV_0; RING_ADD_RZERO; RING_SUM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i < k` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `i:num = k` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`i <= k`; `~(i < k)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "dep" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x:num->A.
       (!j. j < n ==> x j IN ring_carrier s) /\
       (!i. i <= k
            ==> ring_sum s {j | j < n}
                  (\j. ring_mul s ((v:num->num->A) i j) (x j)) = ring_0 s)
       ==> ring_sum s {j | j < n} (\j. ring_mul s (v i j) (x j)) = ring_0 s`
  (LABEL_TAC "all") THENL
   [INDUCT_TAC THENL [MESON_TAC[LE_0]; FIRST_X_ASSUM(LABEL_TAC "ih")] THEN
    X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:A ring`; `dd:A->A`; `n:num`;
                   `(v:num->num->A) i`; `x:num->A`;
                   `(v:num->num->A)(i + 1)`] ABC_ZERO_WRONSKIAN_LEIB) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sum s {j | j < n}
        (\j. ring_mul s ((v:num->num->A) i j) ((x:num->A) j)) = ring_0 s /\
      ring_sum s {j | j < n}
        (\j. ring_mul s ((v:num->num->A) i j) ((dd:A->A)(x j))) = ring_0 s`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN USE_THEN "ih" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      USE_THEN "stable" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABC_ZERO_WRONSKIAN_DERIV_0; RING_ADD_LZERO; RING_SUM;
      ADD1] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:A ring`; `{i:num | i < n}`; `v:num->num->A`]
    ABC_ZERO_WRONSKIAN_DOMAIN_KERNEL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  EXISTS_TAC `x:num->A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN USE_THEN "all" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY UNDISCH_TAC [`l <= k`; `k < n`] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A derivation killing all entries kills the determinant.                   *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_KILLED_DET = prove
 (`!(s:A ring) (dd:A->A) (t:K->bool) (m:K->K->A).
        FINITE t /\ abc_zero_derivation s dd /\
        (!i j. i IN t /\ j IN t ==> m i j IN ring_carrier s) /\
        (!i j. i IN t /\ j IN t ==> dd(m i j) = ring_0 s)
        ==> dd(ring_det s t m) = ring_0 s`,
  REWRITE_TAC[abc_zero_derivation] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A ring`; `dd:A->A`; `t:K->bool`; `m:K->K->A`]
    OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_DET) THEN
  ASM_SMT_TAC[RING_SUM_EQ_0; RING_DET_ZERO_ROW]);;

(* ------------------------------------------------------------------------- *)
(* Iterates of derivations (internal lemmas).                                *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_WRONSKIAN_ITER_IN = prove
 (`!(s:A ring) (g:A->A).
        (!x. x IN ring_carrier s ==> g x IN ring_carrier s)
        ==> !n x. x IN ring_carrier s ==> ITER n g x IN ring_carrier s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[ITER]);;

let ABC_ZERO_WRONSKIAN_ITER_0 = prove
 (`!(s:A ring) (g:A->A).
        g(ring_0 s) = ring_0 s ==> !n. ITER n g (ring_0 s) = ring_0 s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ITER]);;

let ABC_ZERO_WRONSKIAN_ITER_MUL = prove
 (`!(s:A ring) (dd:A->A) (qq:A->A) p.
        (!x. x IN ring_carrier s ==> dd x IN ring_carrier s) /\
        (!x. x IN ring_carrier s ==> qq x IN ring_carrier s) /\
        (!x. x IN ring_carrier s ==> ITER p dd x = qq x)
        ==> !m y. y IN ring_carrier s ==> ITER (p * m) dd y = ITER m qq y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; ITER]; ALL_TAC] THEN
  ASM_SMT_TAC[ITER_ALT; ITER_ADD]);;

let ABC_ZERO_WRONSKIAN_ITER_COMM = prove
 (`!(s:A ring) (dd:A->A) (qq:A->A) p.
        (!x. x IN ring_carrier s ==> dd x IN ring_carrier s) /\
        (!x. x IN ring_carrier s ==> ITER p dd x = qq x)
        ==> !l y. y IN ring_carrier s ==> qq(ITER l dd y) = ITER l dd (qq y)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[ABC_ZERO_WRONSKIAN_ITER_IN; ITER_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Eliminating a high iterate by a Wronskian of low iterates.                *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_WRONSKIAN_KILL = prove
 (`!(s:A ring) (dd:A->A) (qq:A->A) p f d.
        integral_domain s /\
        abc_zero_derivation s dd /\ abc_zero_derivation s qq /\
        (!x. x IN ring_carrier s ==> ITER p dd x = qq x) /\
        f IN ring_carrier s /\
        ~(ITER d qq f = ring_0 s) /\
        (!j. d < j ==> ITER j qq f = ring_0 s)
        ==> ~(ring_det s {i | i < d + 1} (\i j. ITER i dd (ITER j qq f)) =
              ring_0 s) /\
            qq(ring_det s {i | i < d + 1} (\i j. ITER i dd (ITER j qq f))) =
            ring_0 s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s ==> (dd:A->A) x IN ring_carrier s) /\
    (!x. x IN ring_carrier s ==> (qq:A->A) x IN ring_carrier s) /\
    dd(ring_0 s) = ring_0 s /\ qq(ring_0 s) = ring_0 s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_zero_derivation; ABC_ZERO_WRONSKIAN_DERIV_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. ITER j (qq:A->A) f IN ring_carrier s) /\
    (!i j. ITER i (dd:A->A) (ITER j (qq:A->A) f) IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABC_ZERO_WRONSKIAN_ITER_IN]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_ZERO_WRONSKIAN_ITER_COMM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "comm") THEN
  MP_TAC(SPEC_ALL ABC_ZERO_WRONSKIAN_ITER_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mul") THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `!i j. (dd:A->A)(ITER i dd (ITER j (qq:A->A) f)) =
            ITER (i + 1) dd (ITER j qq f)`
    ASSUME_TAC THENL [REWRITE_TAC[GSYM ADD1; ITER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`s:A ring`; `dd:A->A`; `d + 1`;
                   `\i j. ITER i (dd:A->A) (ITER j (qq:A->A) f)`]
      ABC_ZERO_WRONSKIAN_KERNEL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC)
                       (LABEL_TAC "ann" o BETA_RULE)))) THEN
    SUBGOAL_THEN `!i. i < d + 1 ==> (x:num->A) i = ring_0 s` MP_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[]] THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `i:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
    USE_THEN "ann" (MP_TAC o SPEC `p * (d - i)`) THEN
    SUBGOAL_THEN
     `ring_sum s {j | j < d + 1}
        (\j. ring_mul s (ITER (p * (d - i)) (dd:A->A)
                           (ITER j (qq:A->A) f)) ((x:num->A) j)) =
      ring_sum s {j | j < d + 1}
        (\j. if j = i then ring_mul s (ITER d qq f) (x i) else ring_0 s)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[ITER_ADD; RING_MUL_RZERO;
       RING_MUL_LZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_MUL;
      INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:A ring`; `{i:num | i < d + 1}`;
                 `\i j. ITER j (dd:A->A) (ITER i (qq:A->A) f)`]
    RING_DET_TRANSP) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:A ring`; `qq:A->A`; `{i:num | i < d + 1}`;
                 `\i j. ITER j (dd:A->A) (ITER i (qq:A->A) f)`]
    OAI_LINEAR_ALGEBRA_DETERMINANT_JACOBI_DERIV_DET) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `abc_zero_derivation (s:A ring) qq` THEN
    ASM_SIMP_TAC[abc_zero_derivation; FINITE_NUMSEG_LT];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_CASES_TAC `k < d` THENL
   [MATCH_MP_TAC RING_DET_IDENTICAL_ROWS THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `k + 1`] THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ITER];
    MATCH_MP_TAC RING_DET_ZERO_ROW THEN EXISTS_TAC `k:num` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ITER; ABC_ZERO_WRONSKIAN_ITER_0]]);;
