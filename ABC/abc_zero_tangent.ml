(* ========================================================================= *)
(* Invariant tangent derivations for the projection lemma of section 3: the  *)
(* tangent derivation abc_zero_d p s r i k in slot k of the Witt variable i  *)
(* is the invariant derivative along the monomial X (i,k). They commute      *)
(* (ABC_ZERO_COMMUTE_D); in characteristic p, iterating abc_zero_d p s r i k *)
(* p times gives the tangent derivation of the next slot                     *)
(* (ABC_ZERO_ITERATE_D; from multiplication by p and forward differences,    *)
(* ABC/abc_zero_difference.ml); so the base derivations detect p-th powers   *)
(* (ABC_ZERO_ROOT_OF_D, with ABC/abc_zero_root.ml).                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_translate.ml and ABC/abc_zero_root.ml: the    *)
(*   ring of the polynomials is abc_witt_wp r s; the monomial X (i,k) is     *)
(*   monomial_var (i,k); abc_zero_d p s r i k is the function                *)
(*   abc_witt_inv_deriv p s r (monomial_var (i,k)) (the definition, restated *)
(*   as ABC_ZERO_D_APPLY). That it is a derivation is ABC_ZERO_D_DERIVATION  *)
(*   (abc_zero_derivation of the ring abc_witt_wp r s) and ABC_ZERO_D_C (it  *)
(*   kills the constants: the linearity over r).                             *)
(* - A slot is a number k < s (ABC_ZERO_ITERATE_D needs l < s only, as       *)
(*   l = k + 1). ABC_ZERO_COMMUTE_D and the equality of                      *)
(*   ITER p (abc_zero_d p s r i k) with abc_zero_d p s r i l are stated on   *)
(*   the carrier of abc_witt_wp r s.                                         *)
(* - Characteristic p is ring_char r = p; the perfect field of               *)
(*   ABC_ZERO_ROOT_OF_D is a ring k with perfect_field k, and the p-th power *)
(*   of g is poly_pow k g p.                                                 *)
(* - Inherited from the Witt ring (ABC/abc_witt_vec.ml): the statements      *)
(*   assume prime p /\ ~(p = 2).                                             *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_witt_basic.ml";;
needs "ABC/abc_witt_translate.ml";;
needs "ABC/abc_zero_difference.ml";;
needs "ABC/abc_zero_root.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Monomials and invariant derivatives (internal lemmas).                    *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_TANGENT_VAR_NE_1 = prove
 (`!v:W. ~(monomial_1 = monomial_var v)`,
  ASM_SMT_TAC[monomial_1; monomial_var]);;

let ABC_ZERO_TANGENT_INV_DERIV_ADD = prove
 (`!p s (r:A ring) n (f:(V#num->num)->A) g.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring r (:V#num)) /\
        g IN ring_carrier(poly_ring r (:V#num))
        ==> abc_witt_inv_deriv p s r n (poly_add r f g) =
            poly_add r (abc_witt_inv_deriv p s r n f)
                       (abc_witt_inv_deriv p s r n g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_WITT_COADD_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:(V#num->num)->A`; `g:(V#num->num)->A`] o
    MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  ASM_SIMP_TAC[POLY_RING; FUN_EQ_THM; ABC_WITT_COEFF_INV_DERIV; poly_add]);;

let ABC_ZERO_TANGENT_MUL_EQ_VAR = prove
 (`!(a:W->num) b v.
        monomial_mul a b = monomial_var v <=>
        a = monomial_1 /\ b = monomial_var v \/
        a = monomial_var v /\ b = monomial_1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[monomial_mul; monomial_var; monomial_1; FUN_EQ_THM] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tangent derivations.                                                  *)
(* ------------------------------------------------------------------------- *)

let abc_zero_d = new_definition
 `abc_zero_d p s (r:A ring) (i:V) (k:num) =
        abc_witt_inv_deriv p s r (monomial_var (i,k))`;;

let ABC_ZERO_D_APPLY = prove
 (`!p s (r:A ring) (i:V) k f.
        abc_zero_d p s r i k f =
        abc_witt_inv_deriv p s r (monomial_var (i,k)) f`,
  REWRITE_TAC[abc_zero_d]);;

let ABC_ZERO_D_DERIVATION = prove
 (`!p s (r:A ring) (i:V) k.
        prime p /\ ~(p = 2)
        ==> abc_zero_derivation (abc_witt_wp r s) (abc_zero_d p s r i k)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[abc_zero_derivation; abc_zero_d;
    ABC_WITT_INV_DERIV_WP] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[abc_witt_wp; POLY_RING; ABC_ZERO_TANGENT_INV_DERIV_ADD;
      POLY_RING_MONO; SUBSET_UNIV];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:(V#num->num)->A`; `g:(V#num->num)->A`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[abc_witt_wp; CONJUNCT2 POLY_RING] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `monomial_var(i:V,k:num)`;
                 `f:(V#num->num)->A`; `g:(V#num->num)->A`]
    ABC_WITT_INV_DERIV_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MONOMIAL_VARS_VAR; FINITE_SING];
    REWRITE_TAC[abc_witt_wp] THEN
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `{(m1,m2) | monomial_mul m1 m2 = monomial_var(i:V,k:num)} =
    {(monomial_1,monomial_var(i,k)),(monomial_var(i,k),monomial_1)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_INSERT;
                NOT_IN_EMPTY; PAIR_EQ; ABC_ZERO_TANGENT_MUL_EQ_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:(V#num->num)->A) b.
          a IN ring_carrier(poly_ring r {v:V#num | SND v < s}) /\
          b IN ring_carrier(poly_ring r {v:V#num | SND v < s})
          ==> poly_mul r a b IN ring_carrier(poly_ring r {v:V#num | SND v <
            s})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; POLY_RING];
    ALL_TAC] THEN
  ASM_SMT_TAC[abc_witt_wp; RING_SUM_2; ABC_WITT_INV_DERIV_WP;
    ABC_ZERO_TANGENT_VAR_NE_1; ABC_WITT_INV_DERIV_ZERO; POLY_RING;
    POLY_MUL_SYM; RING_POLYNOMIAL_IMP_POWERSERIES; IN_POLY_RING_CARRIER]);;

let ABC_ZERO_D_C = prove
 (`!p s (r:A ring) (i:V) k c.
        prime p /\ ~(p = 2) /\ c IN ring_carrier r
        ==> abc_zero_d p s r i k (poly_const r c) = poly_0 r`,
  SIMP_TAC[abc_zero_d; ABC_WITT_INV_DERIV_C; ABC_ZERO_TANGENT_VAR_NE_1]);;

let ABC_ZERO_COMMUTE_D = prove
 (`!p s (r:A ring) (i:V) j k l f.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> abc_zero_d p s r i k (abc_zero_d p s r j l f) =
            abc_zero_d p s r j l (abc_zero_d p s r i k f)`,
  SIMP_TAC[abc_zero_d; ABC_WITT_INV_DERIV_COMM]);;

(* ------------------------------------------------------------------------- *)
(* Pulses: translating one Witt slot (internal lemmas).                      *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_TANGENT_PULSE_W = prove
 (`!p s (R:B ring) (v0:V#num) a j.
        prime p /\ ~(p = 2) /\ SND v0 < s /\ a IN ring_carrier R
        ==> (\k. if (j,k) = v0 then a else ring_0 R) IN
            ring_carrier(abc_witt_w p s R)`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; RING_0]);;

let ABC_ZERO_TANGENT_PULSE_P = prove
 (`!p s (R:B ring) (i:V) k l a j.
        prime p /\ ~(p = 2) /\ ring_char R = p /\ l = k + 1 /\ l < s /\
        a IN ring_carrier R
        ==> ring_mul (abc_witt_w p s R) (ring_of_num (abc_witt_w p s R) p)
              (\k'. if (j,k') = (i,k) then a else ring_0 R) =
            (\k'. if (j,k') = (i,l) then ring_pow R a p else ring_0 R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `l = k + 1` SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `(\k'. if (j:V,k') = (i,k) then (a:B) else ring_0 R) IN
    ring_carrier(abc_witt_w p s R) /\
    (\k'. if (j:V,k') = (i,k + 1) then ring_pow R (a:B) p else ring_0 R) IN
    ring_carrier(abc_witt_w p s R)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABC_ZERO_TANGENT_PULSE_W THEN
    ASM_SMT_TAC[RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_WITT_W_EXT THEN
  ASM_SMT_TAC[RING_MUL; RING_OF_NUM; ABC_WITT_W_SLOT_P_MUL; RING_POW_ZERO;
    PRIME_IMP_NZ]);;

let ABC_ZERO_TANGENT_PULSE_MONOMIAL = prove
 (`!(r:A ring) (R:B ring) h (v0:V#num) a m.
        ring_homomorphism(r,R) h /\ a IN ring_carrier R /\
        FINITE(monomial_vars m)
        ==> abc_witt_waeval (r,R) h (\j k. if (j,k) = v0 then a else ring_0 R)
              (tr_mv_polynomial_monomial r m (ring_1 r)) =
            if monomial_vars m SUBSET {v0} then ring_pow R a (m v0)
            else ring_0 R`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_WITT_WAEVAL_MONOMIAL; RING_1] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  SUBGOAL_THEN
   `ring_product (R:B ring) (monomial_vars m)
      (\v:V#num. ring_pow R (if v = v0 then a else ring_0 R) (m v)) IN
    ring_carrier R`
  (fun th -> SIMP_TAC[th; RING_MUL_LID]) THENL [REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_CASES_TAC `(v0:V#num) IN monomial_vars m` THENL
     [SUBGOAL_THEN `monomial_vars (m:V#num->num) = {v0}` SUBST1_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_PRODUCT_SING; RING_POW];
      SUBGOAL_THEN `monomial_vars (m:V#num->num) = {}` SUBST1_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[RING_PRODUCT_CLAUSES] THEN
      UNDISCH_TAC `~((v0:V#num) IN monomial_vars m)` THEN
      ASM_SIMP_TAC[monomial_vars; IN_ELIM_THM; ring_pow]];
    MATCH_MP_TAC RING_PRODUCT_ZERO THEN
    UNDISCH_TAC `~(monomial_vars (m:V#num->num) SUBSET {v0})` THEN
    REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP; IN_SING] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:V#num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `v:V#num` THEN ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    UNDISCH_TAC `(v:V#num) IN monomial_vars m` THEN
    SIMP_TAC[monomial_vars; IN_ELIM_THM]]);;

let ABC_ZERO_TANGENT_INV_DERIV_INFINITE = prove
 (`!p s (r:A ring) (m:V#num->num) g.
        prime p /\ ~(p = 2) /\ g IN ring_carrier(abc_witt_wp r s) /\
        INFINITE(monomial_vars m)
        ==> abc_witt_inv_deriv p s r m g = poly_0 r`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `n:V#num->num` THEN
  REWRITE_TAC[ABC_WITT_COEFF_INV_DERIV; POLY_0] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `g:(V#num->num)->A`]
    ABC_WITT_COADD_POLYNOMIAL) THEN
  ASM_SMT_TAC[IN_POLY_RING_CARRIER; ring_polynomial; ring_powerseries;
    TR_SUM_ELIM_MONOMIAL_VARS; INFINITE; FINITE_UNION; FINITE_IMAGE_INJ_EQ]);;

let ABC_ZERO_TANGENT_PULSE_STEP = prove
 (`!p s (r:A ring) (R:B ring) h (v0:V#num) a (g:(V#num->num)->A).
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,R) h /\ SND v0 < s /\
        a IN ring_carrier R /\ g IN ring_carrier(abc_witt_wp r s)
        ==> ?S. FINITE S /\ ~(0 IN S) /\ 1 IN S /\
                !x. (!i. x i IN ring_carrier(abc_witt_w p s R))
                    ==> ring_sub R
                          (abc_witt_waeval (r,R) h
                             (\i. ring_add (abc_witt_w p s R) (x i)
                                    (\k. if (i,k) = v0 then a else ring_0
                                      R)) g)
                          (abc_witt_waeval (r,R) h x g) =
                        ring_sum R S
                          (\j. ring_mul R (ring_pow R a j)
                                 (abc_witt_waeval (r,R) h x
                                    (abc_witt_inv_deriv p s r
                                       (\v. if v = v0 then j else 0) g)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `sg = \j:num. \v:V#num. if v = v0 then j else 0` THEN
  ABBREV_TAC
   `t = monomial_1 INSERT ((sg:num->V#num->num) 1) INSERT
        abc_witt_inv_support p s r (g:(V#num->num)->A)` THEN
  SUBGOAL_THEN `FINITE(t:(V#num->num)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[FINITE_INSERT;
     ABC_WITT_FINITE_INV_SUPPORT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. (sg:num->V#num->num) i = sg j ==> i = j` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sg:num->V#num->num) 0 = monomial_1` ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN REWRITE_TAC[monomial_1; COND_ID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. monomial_vars((sg:num->V#num->num) j) SUBSET {v0} /\
        FINITE(monomial_vars(sg j)) /\ sg j v0 = j`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "sg" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; IN_SING] THEN
       MESON_TAC[];
      MESON_TAC[FINITE_SUBSET; FINITE_SING]];
    ALL_TAC] THEN
  ABBREV_TAC `S = {j | 0 < j /\ (sg:num->V#num->num) j IN t}` THEN
  SUBGOAL_THEN `FINITE(S:num->bool) /\ ~(0 IN S)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; LT_REFL] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{j | (sg:num->V#num->num) j IN t}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_INJ THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `S:num->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:V->num->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `R:B ring`; `h:A->B`;
                 `x:V->num->B`;
                 `\i:V. \k:num. if (i,k) = v0 then (a:B) else ring_0 R`;
                 `g:(V#num->num)->A`; `t:(V#num->num)->bool`]
    ABC_WITT_WAEVAL_ADD_OF_SUBSET) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ABC_ZERO_TANGENT_PULSE_W];
      EXPAND_TAC "t" THEN SET_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!m. FINITE(monomial_vars m) /\ monomial_vars m SUBSET {v0:V#num}
        ==> m = (sg:num->V#num->num) (m v0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "sg" THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `v:V#num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `monomial_vars (m:V#num->num) SUBSET {v0}` THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; IN_SING] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let sm = lhand(lhand w) in
    MP_TAC(ISPECL [`R:B ring`; rand sm;
                   `IMAGE (sg:num->V#num->num) (0 INSERT S)`;
                   `t:(V#num->num)->bool`] RING_SUM_SUPERSET)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INSERT] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN REWRITE_TAC[IN_INSERT];
        UNDISCH_TAC `(j:num) IN S` THEN EXPAND_TAC "S" THEN
        SIMP_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    X_GEN_TAC `m:V#num->num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `FINITE(monomial_vars(m:V#num->num))` THENL
     [ASM_SIMP_TAC[ABC_ZERO_TANGENT_PULSE_MONOMIAL] THEN
      COND_CASES_TAC THENL
       [SUBGOAL_THEN
         `(m:V#num->num) IN IMAGE (sg:num->V#num->num) (0 INSERT S)`
        MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(m:V#num->num) v0` THEN
        ASM_SIMP_TAC[IN_INSERT] THEN EXPAND_TAC "S" THEN
        ASM_SMT_TAC[];
        ASM_SIMP_TAC[RING_MUL_RZERO; ABC_WITT_WAEVAL_IN_CARRIER]];
      ASM_SMT_TAC[ABC_ZERO_TANGENT_INV_DERIV_INFINITE; INFINITE;
        abc_witt_waeval; POLY_CONST_0; POLY_EXTEND_CONST; RING_0;
        RING_HOMOMORPHISM_0; RING_MUL_LZERO; POLY_EXTEND]];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; o_THM; ABC_WITT_INV_DERIV_ZERO] THEN
  ASM_SIMP_TAC[ABC_ZERO_TANGENT_PULSE_MONOMIAL; MONOMIAL_VARS_1; FINITE_EMPTY;
    EMPTY_SUBSET; monomial_1; ring_pow] THEN
  ASM_SIMP_TAC[RING_MUL_RID; ABC_WITT_WAEVAL_IN_CARRIER] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
   `!R:B ring x y z. x IN ring_carrier R /\ y = z
                     ==> ring_sub R (ring_add R x y) x = z`)) THEN
  REWRITE_TAC[ABC_WITT_WAEVAL_IN_CARRIER; RING_SUM] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[o_THM; ABC_ZERO_TANGENT_PULSE_MONOMIAL] THEN
  ASM_SMT_TAC[RING_MUL_SYM; ABC_WITT_WAEVAL_IN_CARRIER; RING_POW]);;

let ABC_ZERO_TANGENT_ITER_CONG = prove
 (`!(S:B->bool) f g n x.
        (!y. y IN S ==> f y = g y /\ g y IN S) /\ x IN S
        ==> ITER n f x = ITER n g x /\ ITER n g x IN S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN ASM_MESON_TAC[]);;

let ABC_ZERO_TANGENT_ITER_CORE = prove
 (`!p s (r:A ring) (i:V) k l f
    (FF:((V#num->num)->A)->(V->num->(1->num)->(V#num->num)->A)->
        (1->num)->(V#num->num)->A)
    tr D E nm (x0:V->num->(1->num)->(V#num->num)->A).
        prime p /\ ~(p = 2) /\ ring_char r = p /\ l < s /\ l = k + 1 /\
        f IN ring_carrier(abc_witt_wp r s) /\
        (!y j. nm y j =
               if y j IN ring_carrier(abc_witt_w p s
                            (poly_ring (poly_ring r (:V#num)) (:1)))
               then y j
               else ring_0(abc_witt_w p s
                            (poly_ring (poly_ring r (:V#num)) (:1)))) /\
        (!g y. FF g y =
               abc_witt_waeval (r,poly_ring (poly_ring r (:V#num)) (:1))
                 (poly_const (poly_ring r (:V#num)) o poly_const r) (nm y)
                 (if g IN ring_carrier(abc_witt_wp r s) then g else poly_0
                   r)) /\
        (!y j. tr y j =
               ring_add (abc_witt_w p s (poly_ring (poly_ring r (:V#num))
                 (:1)))
                 (nm y j)
                 (\k'. if (j,k') = (i,k)
                       then poly_var (poly_ring r (:V#num)) one
                       else ring_0 (poly_ring (poly_ring r (:V#num)) (:1)))) /\
        (!n g. D n g =
               if g IN ring_carrier(abc_witt_wp r s)
               then abc_witt_inv_deriv p s r (\v. if v = (i,k) then n else 0) g
               else poly_0 r) /\
        (!n g. E n g =
               if g IN ring_carrier(abc_witt_wp r s)
               then abc_witt_inv_deriv p s r (\v. if v = (i,l) then n else 0) g
               else poly_0 r) /\
        (!j k'. x0 j k' = poly_const (poly_ring r (:V#num)) (abc_witt_wx r
          s j k'))
        ==> ITER p (abc_zero_d p s r i k) f = abc_zero_d p s r i l f`,
  (* pulse lab v0 a: the hypothesis of ABC_ZERO_ITERATE_INFINITESIMAL for    *)
  (* the translation by a in the slot v0; lab labels that slot's derivative. *)
  let pulse lab v0 a =
    X_GEN_TAC `g:(V#num->num)->A` THEN
    ASM_CASES_TAC `(g:(V#num->num)->A) IN ring_carrier(abc_witt_wp r s)` THENL
     [MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`;
        `poly_ring (poly_ring (r:A ring) (:V#num)) (:1)`;
        `(poly_const (poly_ring r (:V#num)) o poly_const (r:A ring)):
         A->(1->num)->(V#num->num)->A`;
        v0; a; `g:(V#num->num)->A`] ABC_ZERO_TANGENT_PULSE_STEP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `S:num->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ps"))))) THEN
      EXISTS_TAC `S:num->bool` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `y:V->num->(1->num)->(V#num->num)->A` THEN
      USE_THEN "FF" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "nmtr" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "DEw" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN lab (fun th -> REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[];
      EXISTS_TAC `{1}` THEN ASM_SIMP_TAC[FINITE_SING; IN_SING; ARITH_EQ;
        RING_SUM_SING; RING_SUB_REFL; RING_0; RING_MUL_RZERO; RING_POW]] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "nm") (CONJUNCTS_THEN2 (LABEL_TAC "FF")
      (CONJUNCTS_THEN2 (LABEL_TAC "tr") (CONJUNCTS_THEN2 (LABEL_TAC "D")
       (CONJUNCTS_THEN2 (LABEL_TAC "E") (LABEL_TAC "x0")))))))))))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,poly_ring (poly_ring r (:V#num)) (:1))
      (poly_const (poly_ring r (:V#num)) o poly_const (r:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_char(poly_ring (poly_ring r (:V#num)) (:1)) = p /\
    poly_var (poly_ring (r:A ring) (:V#num)) one IN
    ring_carrier(poly_ring (poly_ring r (:V#num)) (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_CHAR_POLY_RING; POLY_VAR; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(y:V->num->(1->num)->(V#num->num)->A) (j:V).
       nm y j IN ring_carrier(abc_witt_w p s
                     (poly_ring (poly_ring (r:A ring) (:V#num)) (:1)))`
  (LABEL_TAC "nmc") THENL
   [ASM_SMT_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(y:V->num->(1->num)->(V#num->num)->A).
        (!j. y j IN ring_carrier(abc_witt_w p s
                        (poly_ring (poly_ring (r:A ring) (:V#num)) (:1))))
        ==> nm y = y`
  (LABEL_TAC "nmid") THENL
   [ASM_SIMP_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:(1->num)->(V#num->num)->A) (v0:V#num) (j:V).
        a IN ring_carrier(poly_ring (poly_ring r (:V#num)) (:1)) /\
        SND v0 < s
        ==> (\k'. if (j,k') = v0 then a
                  else ring_0 (poly_ring (poly_ring (r:A ring) (:V#num)) (:1)))
            IN ring_carrier(abc_witt_w p s
                  (poly_ring (poly_ring r (:V#num)) (:1)))`
  (LABEL_TAC "pw") THENL
   [ASM_SIMP_TAC[ABC_ZERO_TANGENT_PULSE_W];
    ALL_TAC] THEN
  SUBGOAL_THEN `k < s /\ SND(i:V,k:num) < s /\ SND(i:V,l:num) < s`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(y:V->num->(1->num)->(V#num->num)->A) (j:V).
       tr y j IN ring_carrier(abc_witt_w p s
                    (poly_ring (poly_ring (r:A ring) (:V#num)) (:1)))`
  (LABEL_TAC "trc") THENL
   [REPEAT GEN_TAC THEN USE_THEN "tr" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_ADD THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (y:V->num->(1->num)->(V#num->num)->A) (j:V).
       ITER (SUC n) tr y j =
       ring_add (abc_witt_w p s (poly_ring (poly_ring r (:V#num)) (:1)))
         (nm y j)
         (ring_mul (abc_witt_w p s (poly_ring (poly_ring r (:V#num)) (:1)))
            (ring_of_num (abc_witt_w p s
               (poly_ring (poly_ring (r:A ring) (:V#num)) (:1))) (SUC n))
            (\k'. if (j,k') = (i,k)
                  then poly_var (poly_ring r (:V#num)) one
                  else ring_0 (poly_ring (poly_ring r (:V#num)) (:1))))`
  (LABEL_TAC "it") THENL
   [INDUCT_TAC THENL
     [REPEAT GEN_TAC THEN ASM_SIMP_TAC[ITER; GSYM ONE; RING_OF_NUM_1;
        RING_MUL_LID];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[ITER] THEN
    USE_THEN "tr" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `nm (ITER (SUC n) tr (y:V->num->(1->num)->(V#num->num)->A)) (j:V) =
      ITER (SUC n) tr y j`
    SUBST1_TAC THENL
     [USE_THEN "nm" (fun th -> REWRITE_TAC[th]) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `~(ITER (SUC n) tr (y:V->num->(1->num)->(V#num->num)->A) (j:V) IN
          ring_carrier(abc_witt_w p s
             (poly_ring (poly_ring (r:A ring) (:V#num)) (:1))))` THEN
      ONCE_REWRITE_TAC[ITER] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[ring_of_num] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `!R:B ring a c x.
        ring_add R (ring_add R a (ring_mul R (ring_add R c (ring_1 R)) x)) x =
        ring_add R a (ring_mul R (ring_add R (ring_add R c (ring_1 R))
          (ring_1 R)) x)`)) THEN
    ASM_SIMP_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `SUC(p - 1) = p` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP PRIME_IMP_NZ (ASSUME `prime p`)) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(y:V->num->(1->num)->(V#num->num)->A) (j:V).
       ITER p tr y j =
       ring_add (abc_witt_w p s (poly_ring (poly_ring r (:V#num)) (:1)))
         (nm y j)
         (\k'. if (j,k') = (i,l)
               then ring_pow (poly_ring (poly_ring r (:V#num)) (:1))
                      (poly_var (poly_ring r (:V#num)) one) p
               else ring_0 (poly_ring (poly_ring (r:A ring) (:V#num)) (:1)))`
  (LABEL_TAC "itp") THENL
   [REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC
     (LAND_CONV o RATOR_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV)
     [SYM(ASSUME `SUC(p - 1) = p`)] THEN
    ASM_SIMP_TAC[ABC_ZERO_TANGENT_PULSE_P];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(y:V->num->(1->num)->(V#num->num)->A).
       nm (tr y) =
       (\j. ring_add (abc_witt_w p s (poly_ring (poly_ring r (:V#num)) (:1)))
              (nm y j)
              (\k'. if (j,k') = (i:V,k)
                    then poly_var (poly_ring r (:V#num)) one
                    else ring_0 (poly_ring (poly_ring (r:A ring) (:V#num))
                                           (:1)))) /\
       nm (ITER p tr y) =
       (\j. ring_add (abc_witt_w p s (poly_ring (poly_ring r (:V#num)) (:1)))
              (nm y j)
              (\k'. if (j,k') = (i,l)
                    then ring_pow (poly_ring (poly_ring r (:V#num)) (:1))
                           (poly_var (poly_ring r (:V#num)) one) p
                    else ring_0 (poly_ring (poly_ring r (:V#num)) (:1))))`
  (LABEL_TAC "nmtr") THENL
   [GEN_TAC THEN CONJ_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `j:V` THEN BETA_TAC THEN
    USE_THEN "nm" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
     [USE_THEN "trc" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "tr" MATCH_ACCEPT_TAC;
      USE_THEN "itp" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[RING_ADD; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (g:(V#num->num)->A).
       (D:num->((V#num->num)->A)->(V#num->num)->A) n g IN
         ring_carrier(abc_witt_wp (r:A ring) s) /\
       (E:num->((V#num->num)->A)->(V#num->num)->A) n g IN
         ring_carrier(abc_witt_wp r s)`
  (LABEL_TAC "DEw") THENL
   [ASM_SMT_TAC[ABC_WITT_INV_DERIV_WP; RING_0; abc_witt_wp;
      POLY_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:V->num->(1->num)->(V#num->num)->A).
       abc_witt_waeval (r,poly_ring (poly_ring r (:V#num)) (:1))
         (poly_const (poly_ring r (:V#num)) o poly_const r) x (poly_0 r) =
       ring_0 (poly_ring (poly_ring (r:A ring) (:V#num)) (:1))`
  (LABEL_TAC "wa0") THENL
   [ASM_SMT_TAC[abc_witt_waeval; POLY_EXTEND_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:(V#num->num)->A). g IN ring_carrier(abc_witt_wp r s)
        ==> abc_zero_d p s r i k g IN ring_carrier(abc_witt_wp (r:A ring) s)`
  (LABEL_TAC "zdw") THENL
   [ASM_SIMP_TAC[abc_zero_d; ABC_WITT_INV_DERIV_WP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ITER n ((D:num->((V#num->num)->A)->(V#num->num)->A) 1) f =
        ITER n (abc_zero_d p s r i k) f /\
        ITER n (abc_zero_d p s r i k) f IN
          ring_carrier(abc_witt_wp (r:A ring) s)`
  (LABEL_TAC "G1") THENL
   [INDUCT_TAC THEN ASM_SMT_TAC[ITER; abc_zero_d; monomial_var];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(E:num->((V#num->num)->A)->(V#num->num)->A) 1 f =
    abc_zero_d p s r i l f /\
    abc_zero_d p s r i l f IN ring_carrier(abc_witt_wp (r:A ring) s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[abc_zero_d; monomial_var; ABC_WITT_INV_DERIV_WP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:(V#num->num)->A). g IN ring_carrier(abc_witt_wp r s)
        ==> coeff 0 (FF g (x0:V->num->(1->num)->(V#num->num)->A)) = g`
  (LABEL_TAC "G3") THENL
   [X_GEN_TAC `g:(V#num->num)->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x0:V->num->(1->num)->(V#num->num)->A) =
      (\j. poly_const (poly_ring r (:V#num)) o abc_witt_wx r s j)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FUN_EQ_THM; o_THM];
      ALL_TAC] THEN
    USE_THEN "FF" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[ASSUME `(g:(V#num->num)->A) IN ring_carrier(abc_witt_wp r
      s)`] THEN
    SUBGOAL_THEN
     `(nm:(V->num->(1->num)->(V#num->num)->A)->
          V->num->(1->num)->(V#num->num)->A)
        (\j. poly_const (poly_ring r (:V#num)) o abc_witt_wx r s j) =
      (\j:V. poly_const (poly_ring (r:A ring) (:V#num)) o abc_witt_wx r s j)`
    SUBST1_TAC THENL
     [USE_THEN "nmid" MATCH_MP_TAC THEN X_GEN_TAC `j:V` THEN BETA_TAC THEN
      MATCH_MP_TAC ABC_WITT_W_MAP_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (r:A ring) (:V#num)` THEN
      SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_WX_IN_CARRIER;
               ASSUME `prime p`; ASSUME `~(p = 2)`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `poly_ring (poly_ring (r:A ring) (:V#num))
      (:1)`;
                   `(poly_const (poly_ring r (:V#num)) o poly_const (r:A
                     ring)):
                    A->(1->num)->(V#num->num)->A`;
                   `poly_const (poly_ring (r:A ring) (:V#num)):
                    ((V#num->num)->A)->(1->num)->(V#num->num)->A`; `s:num`;
                   `g:(V#num->num)->A`] ABC_WITT_ALG_HOM_EQ_WAEVAL) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; o_THM] THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[coeff; poly_const; monomial_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (:V#num)`; `p:num`;
    `FF:((V#num->num)->A)->(V->num->(1->num)->(V#num->num)->A)->
        (1->num)->(V#num->num)->A`;
    `tr:(V->num->(1->num)->(V#num->num)->A)->
        V->num->(1->num)->(V#num->num)->A`;
    `D:num->((V#num->num)->A)->(V#num->num)->A`;
    `E:num->((V#num->num)->A)->(V#num->num)->A`;
    `x0:V->num->(1->num)->(V#num->num)->A`; `f:(V#num->num)->A`]
   ABC_ZERO_ITERATE_INFINITESIMAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[RING_CHAR_POLY_RING] THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[ABC_WITT_WAEVAL_IN_CARRIER];
      pulse "D" `(i:V,k:num)` `poly_var (poly_ring (r:A ring) (:V#num)) one`;
      pulse "E" `(i:V,l:num)`
       `ring_pow (poly_ring (poly_ring (r:A ring) (:V#num)) (:1))
          (poly_var (poly_ring r (:V#num)) one) p`];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Iterating p times advances by one slot.                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_ITERATE_D = prove
 (`!p s (r:A ring) (i:V) k l f.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ l < s /\ l = k + 1 /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> ITER p (abc_zero_d p s r i k) f = abc_zero_d p s r i l f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_ZERO_TANGENT_ITER_CORE THEN
  ASM_REWRITE_TAC[GSYM FUN_EQ_THM; ETA_AX; UNWIND_THM2; RIGHT_EXISTS_AND_THM;
    EXISTS_REFL]);;

let ABC_ZERO_ITERATE_D_BASE = prove
 (`!p s (r:A ring) (i:V) k f.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\ k < s /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> ITER (p EXP k) (abc_zero_d p s r i 0) f = abc_zero_d p s r i k f`,
  MAP_EVERY X_GEN_TAC [`p:num`; `s:num`; `r:A ring`; `i:V`] THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f ==> g <=>
                         a /\ b /\ c /\ d ==> e ==> f ==> g`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THENL [REWRITE_TAC[EXP; ITER_1]; ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN
  DISCH_TAC THEN X_GEN_TAC `f:(V#num->num)->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `k < s` ASSUME_TAC THENL
   [UNDISCH_TAC `SUC k < s` THEN ARITH_TAC; ALL_TAC] THEN
  USE_THEN "ih" (fun th -> LABEL_TAC "ih2" (REWRITE_RULE[ASSUME `k < s`]
    th)) THEN
  REWRITE_TAC[EXP; GSYM ITER_MUL] THEN
  TRANS_TAC EQ_TRANS `ITER p (abc_zero_d p s r (i:V) k)
    (f:(V#num->num)->A)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ring_carrier(abc_witt_wp (r:A ring) s):((V#num->num)->A)->bool`;
      `ITER (p EXP k) (abc_zero_d p s (r:A ring) (i:V) 0)`;
      `abc_zero_d p s (r:A ring) (i:V) k`; `p:num`; `f:(V#num->num)->A`]
      ABC_ZERO_TANGENT_ITER_CONG) THEN
    ASM_SIMP_TAC[abc_zero_d; ABC_WITT_INV_DERIV_WP];
    ASM_SMT_TAC[ABC_ZERO_ITERATE_D]]);;

(* ------------------------------------------------------------------------- *)
(* The base tangent derivations detect p-th powers.                          *)
(* ------------------------------------------------------------------------- *)

let ABC_ZERO_ROOT_OF_D = prove
 (`!p s (k:K ring) (f:(V#num->num)->K).
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE(:V) /\
        perfect_field k /\ ring_char k = p /\
        f IN ring_carrier(abc_witt_wp k s) /\
        (!i. abc_zero_d p s k i 0 f = poly_0 k)
        ==> ?g. g IN ring_carrier(abc_witt_wp k s) /\ poly_pow k g p = f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `{v:V#num | SND v < s}`; `p:num`;
                 `\v:V#num. abc_zero_d p s (k:K ring) (FST v) (SND v)`;
                 `f:(V#num->num)->K`] ABC_ZERO_ROOT_OF_FRAME) THEN
  REWRITE_TAC[GSYM abc_witt_wp; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `ring_0(abc_witt_wp (k:K ring) s:((V#num->num)->K) ring) = poly_0 k /\
    (!g. ring_pow (abc_witt_wp k s) g p = poly_pow k (g:(V#num->num)->K) p)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[abc_witt_wp; POLY_RING_CLAUSES]; ALL_TAC] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(:V) CROSS {j:num | j < s}` THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; SUBSET; FORALL_PAIR_THM;
      IN_CROSS; IN_UNIV; IN_ELIM_THM];
    ASM_SMT_TAC[ABC_ZERO_D_DERIVATION];
    ASM_SMT_TAC[ABC_ZERO_D_C];
    MAP_EVERY X_GEN_TAC [`v:V#num`; `w:V#num`] THEN STRIP_TAC THEN
    REWRITE_TAC[abc_zero_d] THEN
    ASM_SMT_TAC[ABC_WITT_CONSTANT_COEFF_INV_DERIV; abc_witt_wp; POLY_VAR;
      poly_var; MONOMIAL_VAR_EQ];
    X_GEN_TAC `v:V#num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM ABC_ZERO_ITERATE_D_BASE] THEN
    SUBGOAL_THEN `~(p EXP SND(v:V#num) = 0)` MP_TAC THENL
     [REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SPEC_TAC(`p EXP SND(v:V#num)`,`m:num`) THEN
    INDUCT_TAC THEN ASM_SMT_TAC[ITER_ALT; ITER_FIXPOINT; poly_0;
      ABC_ZERO_D_C; RING_0]]);;
