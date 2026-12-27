(* ========================================================================= *)
(* Contracting a restriction at the new site NONE (the capacity lemma of     *)
(* the ERH paper). A restriction from the product of a bystander, a          *)
(* diagonal on NONE and the controls, and a wire from NONE to tip, to a      *)
(* tensor on the old sites, contracts to a controlled vector tensor with     *)
(* the bystander (RH_REFLECTION_MIRROR_CAPACITY_CONTRACT); hence an          *)
(* inconsistent test of RH_REFLECTION_MIRROR_ADD_POINT (a cheaper supply     *)
(* restricting to a dearer target) yields expensive controlled vectors in    *)
(* every large dimension (RH_REFLECTION_MIRROR_CAPACITY_OF_INCONSISTENT).    *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_capacity_spec.ml,                       *)
(* RH/rh_reflection_mirror_fit_add_point.ml): objects, the map               *)
(* tr_schanuel_tensor_price_obj_map k SOME, the label over the index set     *)
(* NONE INSERT IMAGE SOME S with the identity map, the edge from NONE to     *)
(* SOME tip and the restriction tr_schanuel_tensor_price_obj_res are as      *)
(* there; the alphabet of two letters is ixnums 2; the existential is over   *)
(* finite nonempty sets Ms, Ds of idx with N <= CARD Ds; v is                *)
(* v:idx->idx->A with values in the carrier; a price on the plane is p       *)
(* with tr_schanuel_tensor_price_is_price k p; the controls are a set S      *)
(* with FINITE S.                                                            *)
(* The lemmas RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_... are internal     *)
(* to the proofs.                                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_capacity_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas for RH_REFLECTION_MIRROR_CAPACITY_CONTRACT: the layouts,  *)
(* iterated sums over formats, the left and right sums, and splitting a      *)
(* pure tensor at the site NONE.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_REL_BIG = prove
 (`!(R:(real^2)layout) (X:(real^2)layout) S Ms Ds u
    rho lam e1 e2 y rho' lam' e1' e2' y'.
     FINITE S /\ FINITE Ms /\ FINITE Ds
     ==> tr_tensor_layout_fmt
           (tr_tensor_layout_prod
             (tr_tensor_layout_prod
               (tr_tensor_layout_prod (tr_tensor_layout_map R SOME)
                 (tr_tensor_layout_shared (NONE INSERT IMAGE SOME S)
                    (\i:(real^2)option. i) Ms))
               (tr_tensor_layout_wire NONE (SOME rh_reflection_mirror_tip) Ds))
             (tr_tensor_layout_map X SOME)) =
         ixprod (ixprod (ixprod (tr_tensor_layout_fmt R)
                                (ixpi (NONE INSERT IMAGE SOME S) (\i. Ms)))
                        (ixprod Ds Ds))
                (tr_tensor_layout_fmt X) /\
         (tr_tensor_layout_rel
           (tr_tensor_layout_prod
             (tr_tensor_layout_prod
               (tr_tensor_layout_prod (tr_tensor_layout_map R SOME)
                 (tr_tensor_layout_shared (NONE INSERT IMAGE SOME S)
                    (\i:(real^2)option. i) Ms))
               (tr_tensor_layout_wire NONE (SOME rh_reflection_mirror_tip) Ds))
             (tr_tensor_layout_map X SOME)) u
           (ixpair (ixpair (ixpair rho lam) (ixpair e1 e2)) y)
           (ixpair (ixpair (ixpair rho' lam') (ixpair e1' e2')) y') <=>
          (rho IN tr_tensor_layout_fmt R /\ rho' IN tr_tensor_layout_fmt R /\
           !s. SOME s = u ==> tr_tensor_layout_rel R s rho rho') /\
          (lam IN ixpi (NONE INSERT IMAGE SOME S) (\i. Ms) /\
           lam' IN ixpi (NONE INSERT IMAGE SOME S) (\i. Ms) /\
           !i. i IN NONE INSERT IMAGE SOME S /\ i = u
               ==> ixapp (NONE INSERT IMAGE SOME S) lam i =
                   ixapp (NONE INSERT IMAGE SOME S) lam' i) /\
          (e1 IN Ds /\ e2 IN Ds /\ e1' IN Ds /\ e2' IN Ds /\
           (u = NONE ==> e1 = e1') /\
           (u = SOME rh_reflection_mirror_tip ==> e2 = e2')) /\
          (y IN tr_tensor_layout_fmt X /\ y' IN tr_tensor_layout_fmt X /\
           !s. SOME s = u ==> tr_tensor_layout_rel X s y y'))`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD_PAIR; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_REL_SHARED; TR_TENSOR_LAYOUT_REL_WIRE;
    FINITE_INSERT; FINITE_IMAGE]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_REL_CTL = prove
 (`!(R:(real^2)layout) (X:(real^2)layout) S Ms Ds t
    rho g j y rho' g' j' y'.
     FINITE S /\ FINITE Ms /\ FINITE Ds
     ==> tr_tensor_layout_fmt
           (tr_tensor_layout_prod
             (tr_tensor_layout_prod R
               (tr_tensor_layout_prod
                  (tr_tensor_layout_shared S (\x:real^2. x) Ms)
                  (tr_tensor_layout_atom rh_reflection_mirror_tip Ds)))
             X) =
         ixprod (ixprod (tr_tensor_layout_fmt R)
                        (ixprod (ixpi S (\x. Ms)) Ds))
                (tr_tensor_layout_fmt X) /\
         (tr_tensor_layout_rel
           (tr_tensor_layout_prod
             (tr_tensor_layout_prod R
               (tr_tensor_layout_prod
                  (tr_tensor_layout_shared S (\x:real^2. x) Ms)
                  (tr_tensor_layout_atom rh_reflection_mirror_tip Ds)))
             X) t
           (ixpair (ixpair rho (ixpair g j)) y)
           (ixpair (ixpair rho' (ixpair g' j')) y') <=>
          tr_tensor_layout_rel R t rho rho' /\
          (g IN ixpi S (\x. Ms) /\ g' IN ixpi S (\x. Ms) /\
           !i. i IN S /\ i = t ==> ixapp S g i = ixapp S g' i) /\
          (j IN Ds /\ j' IN Ds /\ (t = rh_reflection_mirror_tip ==> j = j')) /\
          tr_tensor_layout_rel X t y y')`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD_PAIR; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_SHARED; TR_TENSOR_LAYOUT_REL_ATOM]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_SUM4 = prove
 (`!(k:A ring) A B C D (H:idx->A).
     FINITE A /\ FINITE B /\ FINITE C /\ FINITE D /\
     (!a b c d. a IN A /\ b IN B /\ c IN C /\ d IN D
                ==> H (ixpair (ixpair a b) (ixpair c d)) IN ring_carrier k)
     ==> ring_sum k (ixprod (ixprod A B) (ixprod C D)) H =
         ring_sum k A (\a. ring_sum k B (\b. ring_sum k C (\c.
           ring_sum k D (\d. H (ixpair (ixpair a b) (ixpair c d))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ixprod A B`; `ixprod C D`; `H:idx->A`]
    TR_TENSOR_LAYOUT_RING_SUM_IXPROD) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RING_SUM_IXPROD; RING_SUM; RING_SUM_EQ]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_SUM3 = prove
 (`!(k:A ring) A B C (H:idx->A).
     FINITE A /\ FINITE B /\ FINITE C /\
     (!a b c. a IN A /\ b IN B /\ c IN C
              ==> H (ixpair a (ixpair b c)) IN ring_carrier k)
     ==> ring_sum k (ixprod A (ixprod B C)) H =
         ring_sum k A (\a. ring_sum k B (\b. ring_sum k C (\c.
           H (ixpair a (ixpair b c)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A:idx->bool`; `ixprod B C`; `H:idx->A`]
    TR_TENSOR_LAYOUT_RING_SUM_IXPROD) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
  ASM_SMT_TAC[RING_SUM_EQ; TR_TENSOR_LAYOUT_RING_SUM_IXPROD]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_DELTA = prove
 (`!(k:A ring) (Ds:idx->bool) a c (B:idx->A).
     FINITE Ds /\ a IN Ds /\ c IN ring_carrier k /\
     (!e. e IN Ds ==> B e IN ring_carrier k)
     ==> ring_sum k Ds
           (\e. ring_mul k (ring_mul k c (if a = e then ring_1 k else ring_0 k))
                  (B e)) =
         ring_mul k c (B a)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k Ds (\e. ring_mul k (if a = e then ring_1 k else ring_0 k)
                                  (ring_mul k c ((B:idx->A) e)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_LID; RING_MUL_RZERO; RING_MUL_LZERO;
     RING_MUL];
    ASM_SIMP_TAC[RING_SUM_DELTA_MUL; RING_MUL]]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_AC1 = prove
 (`!(r:A ring) a b c.
     a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
     ==> ring_mul r (ring_mul r a b) c = ring_mul r b (ring_mul r a c)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_AC2 = prove
 (`!(r:A ring) a b c.
     a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
     ==> ring_mul r a (ring_mul r b c) = ring_mul r b (ring_mul r a c)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_SUM_LEFT = prove
 (`!(k:A ring) (S:real^2->bool) Ms Ds (R:(real^2)layout) Rv (h:idx->A).
     FINITE S /\ FINITE Ms /\ FINITE Ds /\
     (!rho. rho IN tr_tensor_layout_fmt R ==> Rv rho IN ring_carrier k) /\
     (!rho lam e1 e2. rho IN tr_tensor_layout_fmt R /\
                      lam IN ixpi (NONE INSERT IMAGE SOME S) (\i. Ms) /\
                      e1 IN Ds /\ e2 IN Ds
                      ==> h (ixpair (ixpair rho lam) (ixpair e1 e2))
                          IN ring_carrier k)
     ==> ring_sum k (ixprod (ixprod (tr_tensor_layout_fmt R)
                                    (ixpi (NONE INSERT IMAGE SOME S) (\i. Ms)))
                            (ixprod Ds Ds))
           (\z. ring_mul k
                  (tr_tensor_tmul k
                     (tr_tensor_tmul k Rv
                        (tr_tensor_shared k (NONE INSERT IMAGE SOME S)))
                     (tr_tensor_wire k) z)
                  (h z)) =
         ring_sum k (tr_tensor_layout_fmt R) (\rho. ring_sum k Ms (\c.
           ring_sum k Ds (\j.
             ring_mul k (Rv rho)
               (h (ixpair (ixpair rho
                             (ixfun (NONE INSERT IMAGE SOME S) (\i. c)))
                          (ixpair j j))))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `J = NONE INSERT IMAGE SOME (S:real^2->bool)` THEN
  SUBGOAL_THEN `FINITE (J:(real^2)option->bool) /\ ~(J = {})`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lam. tr_tensor_shared (k:A ring) (J:(real^2)option->bool) lam
          IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_shared; RING_0; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_fmt (R:(real^2)layout)`;
    `ixpi (J:(real^2)option->bool) (\i. Ms)`; `Ds:idx->bool`; `Ds:idx->bool`;
    `\z. ring_mul k (tr_tensor_tmul k (tr_tensor_tmul k Rv
            (tr_tensor_shared k (J:(real^2)option->bool))) (tr_tensor_wire k) z)
          ((h:idx->A) z)`] RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_SUM4) THEN
  REWRITE_TAC[TR_TENSOR_TMUL_APPLY; TR_TENSOR_WIRE_APPLY] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; TR_BASIC_FINITE_IXPI] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_0; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `rho:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (ixpi J (\i. Ms))
      (\b. ring_mul k (tr_tensor_shared (k:A ring) (J:(real^2)option->bool) b)
             (ring_sum k Ds (\j. ring_mul k ((Rv:idx->A) rho)
                (h (ixpair (ixpair rho b) (ixpair j j))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k Ds (\c. ring_mul k (ring_mul k ((Rv:idx->A) rho)
         (tr_tensor_shared (k:A ring) (J:(real^2)option->bool) b))
         (h (ixpair (ixpair rho b) (ixpair c c))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_DELTA; RING_MUL];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_SUM_EQ; RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_AC1;
      RING_SUM_LMUL; RING_MUL];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_SUM_SHARED_MUL; RING_SUM]]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_SUM_RIGHT = prove
 (`!(k:A ring) (S:real^2->bool) Ms Ds (R:(real^2)layout) Rv
    (v:idx->idx->A) (h:idx->A).
     FINITE S /\ FINITE Ms /\ FINITE Ds /\
     (!rho. rho IN tr_tensor_layout_fmt R ==> Rv rho IN ring_carrier k) /\
     (!c j. c IN Ms /\ j IN Ds ==> v c j IN ring_carrier k) /\
     (!rho g j. rho IN tr_tensor_layout_fmt R /\ g IN ixpi S (\x. Ms) /\
                j IN Ds
                ==> h (ixpair rho (ixpair g j)) IN ring_carrier k)
     ==> ring_sum k (ixprod (tr_tensor_layout_fmt R)
                            (ixprod (ixpi S (\x. Ms)) Ds))
           (\w. ring_mul k
                  (tr_tensor_tmul k Rv
                     (\z. ring_sum k Ms
                            (\c. if ixfst z = ixfun S (\x:real^2. c)
                                 then v c (ixsnd z) else ring_0 k)) w)
                  (h w)) =
         ring_sum k (tr_tensor_layout_fmt R) (\rho. ring_sum k Ms (\c.
           ring_sum k Ds (\j.
             ring_mul k (Rv rho)
               (ring_mul k (v c j)
                  (h (ixpair rho (ixpair (ixfun S (\x. c)) j)))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_fmt (R:(real^2)layout)`;
    `ixpi (S:real^2->bool) (\x. Ms)`; `Ds:idx->bool`;
    `\w. ring_mul k
           (tr_tensor_tmul k Rv
              (\z. ring_sum k Ms
                     (\c. if ixfst z = ixfun (S:real^2->bool) (\x:real^2. c)
                          then (v:idx->idx->A) c (ixsnd z) else ring_0 k)) w)
           ((h:idx->A) w)`] RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_SUM3) THEN
  REWRITE_TAC[TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; TR_BASIC_FINITE_IXPI] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `rho:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k Ds (\j. ring_sum k (ixpi S (\x. Ms)) (\b.
      ring_mul k (ring_mul k ((Rv:idx->A) rho)
        (ring_sum k Ms (\c'. if b = ixfun (S:real^2->bool) (\x:real^2. c')
                             then (v:idx->idx->A) c' j else ring_0 k)))
      ((h:idx->A) (ixpair rho (ixpair b j)))))` THEN
  CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL [`k:A ring`;
      `\b j. ring_mul k (ring_mul k ((Rv:idx->A) rho)
        (ring_sum k Ms (\c'. if b = ixfun (S:real^2->bool) (\x:real^2. c')
                             then (v:idx->idx->A) c' j else ring_0 k)))
      ((h:idx->A) (ixpair rho (ixpair b j)))`;
      `ixpi (S:real^2->bool) (\x. Ms)`; `Ds:idx->bool`] RING_SUM_SWAP)) THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI; RING_MUL; RING_SUM];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k Ds (\j. ring_sum k Ms (\c.
      ring_mul k ((v:idx->idx->A) c j)
        (ring_mul k ((Rv:idx->A) rho)
           ((h:idx->A) (ixpair rho
              (ixpair (ixfun (S:real^2->bool) (\x:real^2. c)) j))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (ixpi S (\x. Ms)) (\b.
        ring_mul k
          (ring_sum k Ms (\c'. if b = ixfun (S:real^2->bool) (\x:real^2. c')
                               then (v:idx->idx->A) c' j else ring_0 k))
          (ring_mul k ((Rv:idx->A) rho)
             ((h:idx->A) (ixpair rho (ixpair b j)))))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_AC1; RING_SUM];
      ASM_SIMP_TAC[RING_SUM_SWAP_DELTA; TR_BASIC_FINITE_IXPI; TR_BASIC_IXFUN_IN_IXPI;
        RING_MUL]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k Ms (\c. ring_sum k Ds (\j.
      ring_mul k ((v:idx->idx->A) c j)
        (ring_mul k ((Rv:idx->A) rho)
           ((h:idx->A) (ixpair rho
              (ixpair (ixfun (S:real^2->bool) (\x:real^2. c)) j))))))` THEN
  CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL [`k:A ring`;
      `\j c. ring_mul k ((v:idx->idx->A) c j)
        (ring_mul k ((Rv:idx->A) rho)
           ((h:idx->A) (ixpair rho
              (ixpair (ixfun (S:real^2->bool) (\x:real^2. c)) j))))`;
      `Ds:idx->bool`; `Ms:idx->bool`] RING_SUM_SWAP)) THEN
    ASM_SMT_TAC[RING_MUL; TR_BASIC_IXFUN_IN_IXPI];
    ASM_SMT_TAC[RING_SUM_EQ; RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_AC2;
      TR_BASIC_IXFUN_IN_IXPI]]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_AT = prove
 (`!(L:(S)layout) t (P:idx->idx->bool).
     (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
            tr_tensor_layout_rel L t x y ==> P x y)
     ==> (!x y. tr_tensor_layout_rel L t x y ==> P x y)`,
  MESON_TAC[TR_TENSOR_LAYOUT_REL_IN]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_LIFT_IN = prove
 (`!(S:real^2->bool) Ms cs g.
     FINITE S /\ cs IN Ms /\ g IN ixpi S (\x. Ms)
     ==> ixfun (NONE INSERT IMAGE SOME S)
           (\i. if i = NONE then cs else ixapp S g (@t. SOME t = i))
         IN ixpi (NONE INSERT IMAGE SOME S) (\i. Ms)`,
  ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_INSERT; FINITE_IMAGE; IN_IMAGE;
    TR_BASIC_IXAPP_IN_IXPI]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_LIFT_APP = prove
 (`!(S:real^2->bool) cs g t.
     FINITE S /\ t IN S
     ==> ixapp (NONE INSERT IMAGE SOME S)
           (ixfun (NONE INSERT IMAGE SOME S)
             (\i. if i = NONE then cs else ixapp S g (@t. SOME t = i)))
           (SOME t) = ixapp S g t`,
  ASM_SMT_TAC[FUN_IN_IMAGE; TR_BASIC_IXAPP_IXFUN; FINITE_INSERT; FINITE_IMAGE]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_SPLIT = prove
 (`!(k:A ring) (S:real^2->bool) Ms Ds (R:(real^2)layout) (X:(real^2)layout)
    (f:idx->A).
   FINITE S /\ FINITE Ms /\ FINITE Ds /\
   tr_tensor_layout_pure k
     (tr_tensor_layout_prod
        (tr_tensor_layout_prod
           (tr_tensor_layout_prod (tr_tensor_layout_map R SOME)
              (tr_tensor_layout_shared (NONE INSERT IMAGE SOME S)
                 (\i:(real^2)option. i) Ms))
           (tr_tensor_layout_wire NONE (SOME rh_reflection_mirror_tip) Ds))
        (tr_tensor_layout_map X SOME)) f
   ==> ?v G. (!c j. c IN Ms /\ j IN Ds ==> v c j IN ring_carrier k) /\
             tr_tensor_layout_pure k
               (tr_tensor_layout_prod
                  (tr_tensor_layout_prod R
                     (tr_tensor_layout_prod
                        (tr_tensor_layout_shared S (\x:real^2. x) Ms)
                        (tr_tensor_layout_atom rh_reflection_mirror_tip Ds)))
                  X) G /\
             !rho c j y. rho IN tr_tensor_layout_fmt R /\ c IN Ms /\ j IN Ds /\
                         y IN tr_tensor_layout_fmt X
                 ==> f (ixpair (ixpair (ixpair rho
                          (ixfun (NONE INSERT IMAGE SOME S) (\i. c)))
                          (ixpair j j)) y) =
                     ring_mul k (v c j)
                       (G (ixpair (ixpair rho (ixpair (ixfun S (\x. c)) j)) y))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `Ms:idx->bool = {}` THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_CONST; RING_1];
    ALL_TAC]) THEN
  (ABBREV_TAC `BL = tr_tensor_layout_prod
     (tr_tensor_layout_prod
       (tr_tensor_layout_prod (tr_tensor_layout_map (R:(real^2)layout) SOME)
         (tr_tensor_layout_shared (NONE INSERT IMAGE SOME (S:real^2->bool))
            (\i:(real^2)option. i) Ms))
       (tr_tensor_layout_wire NONE (SOME rh_reflection_mirror_tip) Ds))
     (tr_tensor_layout_map (X:(real^2)layout) SOME)` THEN
  ABBREV_TAC `sT = {t:real^2 | SOME t IN
                     tr_tensor_layout_supp (BL:((real^2)option)layout)}` THEN
  SUBGOAL_THEN `FINITE (sT:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "sT" THEN MATCH_MP_TAC FINITE_IMAGE_INJ THEN
    REWRITE_TAC[option_INJ; TR_TENSOR_LAYOUT_FINITE_SUPP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `BL:((real^2)option)layout`; `f:idx->A`;
                 `NONE INSERT IMAGE SOME (sT:real^2->bool)`]
   TR_TENSOR_LAYOUT_PURE_FACTOR) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE] THEN ANTS_TAC THENL
   [EXPAND_TAC "sT" THEN REWRITE_TAC[SUBSET; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `i:(real^2)option` THEN
    STRUCT_CASES_TAC(ISPEC `i:(real^2)option` (cases "option")) THEN
    REWRITE_TAC[option_DISTINCT; option_INJ] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A`
    (X_CHOOSE_THEN `ff:(real^2)option->idx->A`
      (CONJUNCTS_THEN2 (LABEL_TAC "c0") (CONJUNCTS_THEN2 (LABEL_TAC "car")
        (CONJUNCTS_THEN2 (LABEL_TAC "at") (LABEL_TAC "eq")))))) THEN
  MP_TAC(ISPECL [`R:(real^2)layout`; `X:(real^2)layout`; `S:real^2->bool`;
    `Ms:idx->bool`; `Ds:idx->bool`]
    RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_REL_BIG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1(SPEC_ALL th)) THEN
                       ASSUME_TAC(GEN_ALL(CONJUNCT2(SPEC_ALL th)))) THEN
  MP_TAC(ISPECL [`R:(real^2)layout`; `X:(real^2)layout`; `S:real^2->bool`;
    `Ms:idx->bool`; `Ds:idx->bool`]
    RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_REL_CTL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1(SPEC_ALL th)) THEN
                       ASSUME_TAC(GEN_ALL(CONJUNCT2(SPEC_ALL th)))) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `cs:idx` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY])) THEN
  (ABBREV_TAC `rho0 = @r. r IN tr_tensor_layout_fmt (R:(real^2)layout)` THEN
  ABBREV_TAC `y0 = @y. y IN tr_tensor_layout_fmt (X:(real^2)layout)` THEN
  EXISTS_TAC
   `\c j. if ixpair (ixpair (ixpair rho0
                (ixfun (NONE INSERT IMAGE SOME (S:real^2->bool))
                       (\i:(real^2)option. c))) (ixpair j j)) y0
           IN tr_tensor_layout_fmt (BL:((real^2)option)layout)
        then (ff:(real^2)option->idx->A) NONE
               (ixpair (ixpair (ixpair rho0
                  (ixfun (NONE INSERT IMAGE SOME S) (\i:(real^2)option. c)))
                (ixpair j j)) y0)
        else ring_0 (k:A ring)` THEN
  EXISTS_TAC
   `\q. ring_mul (k:A ring) c0
          (ring_product k (sT:real^2->bool)
             (\t. (ff:(real^2)option->idx->A) (SOME t)
                    (ixpair (ixpair (ixpair (ixfst (ixfst q))
                       (ixfun (NONE INSERT IMAGE SOME (S:real^2->bool))
                          (\i. if i = NONE then cs
                               else ixapp S (ixfst (ixsnd (ixfst q)))
                                      (@t. SOME t = i))))
                       (ixpair (ixsnd (ixsnd (ixfst q)))
                               (ixsnd (ixsnd (ixfst q)))))
                       (ixsnd q))))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC) THENL
  [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; IN_INSERT];
   (REWRITE_TAC[tr_tensor_layout_pure] THEN
  MAP_EVERY EXISTS_TAC [`sT:real^2->bool`; `c0:A`;
    `\t q. (ff:(real^2)option->idx->A) (SOME t)
                    (ixpair (ixpair (ixpair (ixfst (ixfst q))
                       (ixfun (NONE INSERT IMAGE SOME (S:real^2->bool))
                          (\i. if i = NONE then cs
                               else ixapp S (ixfst (ixsnd (ixfst q)))
                                      (@t. SOME t = i))))
                       (ixpair (ixsnd (ixsnd (ixfst q)))
                               (ixsnd (ixsnd (ixfst q)))))
                       (ixsnd q))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC) THENL
   [(REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `t:real^2` THEN DISCH_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
    TR_BASIC_IXPAIR] THEN REPEAT STRIP_TAC THEN
  USE_THEN "car" MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FUN_IN_IMAGE];
    ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD;
                 RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_LIFT_IN]]);
    (X_GEN_TAC `t:real^2` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_layout_at] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_AT THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  USE_THEN "at" (MP_TAC o SPEC `SOME (t:real^2)`) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_layout_at] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[option_INJ; option_DISTINCT]) THEN
    (ASM_SIMP_TAC[FORALL_UNWIND_THM2; IMP_CONJ_ALT;
       RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_LIFT_IN; IN_INSERT; IN_IMAGE;
       option_DISTINCT; option_INJ; UNWIND_THM1] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_LIFT_APP])];
   (REPEAT STRIP_TAC THEN REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN `rho0 IN tr_tensor_layout_fmt (R:(real^2)layout) /\
                y0 IN tr_tensor_layout_fmt (X:(real^2)layout)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r z. r IN tr_tensor_layout_fmt (R:(real^2)layout) /\
          z IN tr_tensor_layout_fmt (X:(real^2)layout)
          ==> ixpair (ixpair (ixpair r
                (ixfun (NONE INSERT IMAGE SOME (S:real^2->bool))
                       (\i:(real^2)option. c)))
                (ixpair j j)) z IN tr_tensor_layout_fmt (BL:((real^2)option)layout)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI;
      FINITE_INSERT; FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN tr_tensor_layout_fmt (BL:((real^2)option)layout)
        ==> ring_product (k:A ring) (NONE INSERT IMAGE SOME (sT:real^2->bool))
              (\i. (ff:(real^2)option->idx->A) i P) =
            ring_mul k (ff NONE P) (ring_product k sT (\t. ff (SOME t) P))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_CLAUSES; FINITE_IMAGE; IN_IMAGE; RING_PRODUCT_IMAGE; o_DEF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]) THEN
   (SUBGOAL_THEN
   `(ff:(real^2)option->idx->A) NONE
      (ixpair (ixpair (ixpair rho
         (ixfun (NONE INSERT IMAGE SOME (S:real^2->bool)) (\i:(real^2)option. c)))
         (ixpair j j)) y) =
    ff NONE
      (ixpair (ixpair (ixpair rho0
         (ixfun (NONE INSERT IMAGE SOME S) (\i:(real^2)option. c)))
         (ixpair j j)) y0)`
  SUBST1_TAC THENL
   [USE_THEN "at" (MP_TAC o SPEC `NONE:(real^2)option`) THEN
    REWRITE_TAC[IN_INSERT; tr_tensor_layout_at] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[option_DISTINCT; TR_BASIC_IXFUN_IN_IXPI; FINITE_INSERT; FINITE_IMAGE];
    ALL_TAC]) THEN
   (SUBGOAL_THEN
   `ring_product (k:A ring) (sT:real^2->bool)
      (\t. (ff:(real^2)option->idx->A) (SOME t)
        (ixpair (ixpair (ixpair rho
           (ixfun (NONE INSERT IMAGE SOME (S:real^2->bool))
                  (\i:(real^2)option. c)))
           (ixpair j j)) y)) =
    ring_product k sT
      (\t. ff (SOME t)
        (ixpair (ixpair (ixpair rho
           (ixfun (NONE INSERT IMAGE SOME S)
              (\i. if i = NONE then cs
                   else ixapp S (ixfun S (\x:real^2. c)) (@t. SOME t = i))))
           (ixpair j j)) y))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `t:real^2` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "at" (MP_TAC o SPEC `SOME (t:real^2)`) THEN ANTS_TAC THENL
     [ASM_SMT_TAC[FUN_IN_IMAGE];
      ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_layout_at] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REFL;
      TR_BASIC_IXFUN_IN_IXPI; FINITE_INSERT; FINITE_IMAGE;
      IN_IMAGE; TR_BASIC_IXAPP_IXFUN];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_AC2 THEN
  ASM_REWRITE_TAC[RING_PRODUCT] THEN
  USE_THEN "car" MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[])]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_PURE_CAR = prove
 (`!(k:A ring) (L:(S)layout) (TT:idx->A).
     tr_tensor_layout_pure k L TT
     ==> !x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k`,
  MESON_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACT = prove
 (`!(k:A ring) (S:real^2->bool) (Ms:idx->bool) (Ds:idx->bool) r x.
        field k /\ FINITE S /\ FINITE Ms /\ FINITE Ds /\
        r IN tr_schanuel_tensor_price_obj k /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_res k
          (tr_schanuel_tensor_price_obj_mul k
             (tr_schanuel_tensor_price_obj_mul k
                (tr_schanuel_tensor_price_obj_map k SOME r)
                (tr_schanuel_tensor_price_raw_obj k
                   (tr_schanuel_tensor_price_raw_label k
                      (NONE INSERT IMAGE SOME S) (\i:(real^2)option. i) Ms)))
             (tr_schanuel_tensor_price_raw_obj k
                (tr_schanuel_tensor_price_raw_edge k NONE
                   (SOME rh_reflection_mirror_tip) Ds)))
          (tr_schanuel_tensor_price_obj_map k SOME x)
        ==> ?v:idx->idx->A.
              (!c j. c IN Ms /\ j IN Ds ==> v c j IN ring_carrier k) /\
              tr_schanuel_tensor_price_obj_res k
                (tr_schanuel_tensor_price_obj_mul k r
                   (rh_reflection_mirror_capacity_controlled k S Ms Ds v))
                x`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 6 DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(real^2)layout#(idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:(real^2)layout#(idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_obj_map; GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ]) THEN
  (REWRITE_TAC[tr_schanuel_tensor_price_raw_prod; tr_schanuel_tensor_price_raw_map;
              tr_schanuel_tensor_price_raw_label; tr_schanuel_tensor_price_raw_edge;
              tr_tensor_layout_res] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:idx->A` (CONJUNCTS_THEN2 (LABEL_TAC "fpure")
    (LABEL_TAC "hres"))) THEN
  USE_THEN "fpure" (LABEL_TAC "fcar" o
    MATCH_MP RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_PURE_CAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `Ms:idx->bool`; `Ds:idx->bool`;
    `FST(r:(real^2)layout#(idx->A))`; `FST(x:(real^2)layout#(idx->A))`;
    `f:idx->A`] RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:idx->idx->A` (X_CHOOSE_THEN `G:idx->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gpure")
      (LABEL_TAC "ident"))))) THEN
  USE_THEN "gpure" (LABEL_TAC "gcar" o
    MATCH_MP RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_PURE_CAR) THEN
  EXISTS_TAC `v:idx->idx->A` THEN ASM_SIMP_TAC[]) THEN
  (REWRITE_TAC[rh_reflection_mirror_capacity_controlled] THEN
  ABBREV_TAC `C = (tr_tensor_layout_prod
        (tr_tensor_layout_shared (S:real^2->bool) (\x:real^2. x) Ms)
        (tr_tensor_layout_atom rh_reflection_mirror_tip Ds),
       \z. ring_sum (k:A ring) Ms
             (\c. if ixfst z = ixfun S (\x:real^2. c) then (v:idx->idx->A) c (ixsnd z)
                  else ring_0 k))` THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_raw (k:A ring) (C:(real^2)layout#(idx->A))`
  ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[tr_schanuel_tensor_price_raw; RING_SUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(real^2)layout#(idx->A)`;
    `C:(real^2)layout#(idx->A)`] TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `tr_schanuel_tensor_price_raw_prod (k:A ring) r (C:(real^2)layout#(idx->A))`;
    `x:(real^2)layout#(idx->A)`] TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW] THEN
  DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "C" THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_prod; tr_tensor_layout_res] THEN
  EXISTS_TAC `G:idx->A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC) THEN
  (USE_THEN "hres" (MP_TAC o SPEC `y:idx`) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_MAP;
               TR_TENSOR_LAYOUT_REL_SHARED; TR_TENSOR_LAYOUT_REL_WIRE;
               TR_TENSOR_LAYOUT_REL_ATOM; FINITE_INSERT; FINITE_IMAGE] THEN
  SUBGOAL_THEN `!z. z IN tr_tensor_layout_fmt (FST(r:(real^2)layout#(idx->A)))
                    ==> SND r z IN ring_carrier k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_SUM_LEFT o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_MAP;
     TR_TENSOR_LAYOUT_REL_SHARED; TR_TENSOR_LAYOUT_REL_WIRE; FINITE_INSERT; FINITE_IMAGE;
     TR_BASIC_IXPAIR_IN_IXPROD];
    DISCH_THEN SUBST1_TAC]) THEN
  (ASM_SIMP_TAC[RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_SUM_RIGHT;
     TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED; TR_TENSOR_LAYOUT_REL_ATOM;
     TR_BASIC_IXPAIR_IN_IXPROD] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `rho:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  USE_THEN "ident" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas for RH_REFLECTION_MIRROR_CAPACITY_OF_INCONSISTENT:        *)
(* powers of objects, words in bits.                                         *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_MUL_AC = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y z.
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        z IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_mul k x y =
            tr_schanuel_tensor_price_obj_mul k y x /\
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_obj_mul k x y) z =
            tr_schanuel_tensor_price_obj_mul k x
              (tr_schanuel_tensor_price_obj_mul k y z) /\
            tr_schanuel_tensor_price_obj_mul k x
              (tr_schanuel_tensor_price_obj_mul k y z) =
            tr_schanuel_tensor_price_obj_mul k y
              (tr_schanuel_tensor_price_obj_mul k x z)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_POW_ADD = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) a b.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_pow k x (a + b) =
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_obj_pow k x a)
              (tr_schanuel_tensor_price_obj_pow k x b)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RID; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
      RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_MUL_AC]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_POW_POW = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) a b.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_pow k
              (tr_schanuel_tensor_price_obj_pow k x a) b =
            tr_schanuel_tensor_price_obj_pow k x (a * b)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[MULT_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
    RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_POW_ADD]);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_MUL_POW = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y n.
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_pow k
              (tr_schanuel_tensor_price_obj_mul k x y) n =
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_obj_pow k x n)
              (tr_schanuel_tensor_price_obj_pow k y n)`,
  MATCH_ACCEPT_TAC TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_MUL_POW);;

let RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_WORDS = prove
 (`!n. FINITE (ixpow (ixnums 2) n) /\ ~(ixpow (ixnums 2) n = {}) /\
       CARD (ixpow (ixnums 2) n) = 2 EXP n /\
       tr_tensor_bits (ixpow (ixnums 2) n) = &n`,
  ASM_SMT_TAC[TR_BASIC_FINITE_IXPOW; TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXPOW;
    TR_BASIC_CARD_IXNUMS; TR_TENSOR_BITS_FUN; CARD_CLAUSES; EXP_EQ_0; TR_TENSOR_BITS_EQ;
    REAL_DIV_REFL; LOG_POS_LT]);;

let RH_REFLECTION_MIRROR_CAPACITY_OF_INCONSISTENT = prove
 (`!(k:A ring) (S:real^2->bool) (p:(real^2)layout#(idx->A)->real) M x y a b N.
        field k /\ FINITE S /\ tr_schanuel_tensor_price_is_price k p /\
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        ~(x = tr_schanuel_tensor_price_obj_zero k) /\
        tr_schanuel_tensor_price_obj_res k
          (tr_schanuel_tensor_price_obj_mul k
             (tr_schanuel_tensor_price_obj_mul k
                (tr_schanuel_tensor_price_obj_map k SOME y)
                (tr_schanuel_tensor_price_obj_pow k
                   (tr_schanuel_tensor_price_raw_obj k
                      (tr_schanuel_tensor_price_raw_label k
                         (NONE INSERT IMAGE SOME S) (\i:(real^2)option. i)
                         (ixnums 2))) a))
             (tr_schanuel_tensor_price_obj_pow k
                (tr_schanuel_tensor_price_raw_obj k
                   (tr_schanuel_tensor_price_raw_edge k NONE
                      (SOME rh_reflection_mirror_tip) (ixnums 2))) b))
          (tr_schanuel_tensor_price_obj_map k SOME x) /\
        p y + &a * rh_reflection_mirror_wid k p S + &b * M < p x
        ==> ?(Ms:idx->bool) (Ds:idx->bool) (v:idx->idx->A).
              FINITE Ms /\ FINITE Ds /\ ~(Ms = {}) /\ ~(Ds = {}) /\
              N <= CARD Ds /\
              (!c j. c IN Ms /\ j IN Ds ==> v c j IN ring_carrier k) /\
              ~(rh_reflection_mirror_capacity_controlled k S Ms Ds v =
                tr_schanuel_tensor_price_obj_zero k) /\
              rh_reflection_mirror_wid k p S * tr_tensor_bits Ms +
              M * tr_tensor_bits Ds <=
              p (rh_reflection_mirror_capacity_controlled k S Ms Ds v)`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 6 DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "res") THEN DISCH_THEN(LABEL_TAC "gap") THEN
  ABBREV_TAC `Lb = tr_schanuel_tensor_price_raw_obj (k:A ring)
                     (tr_schanuel_tensor_price_raw_label k
                        (NONE INSERT IMAGE SOME (S:real^2->bool))
                        (\i:(real^2)option. i) (ixnums 2))` THEN
  ABBREV_TAC `Eg = tr_schanuel_tensor_price_raw_obj (k:A ring)
                     (tr_schanuel_tensor_price_raw_edge k NONE
                        (SOME rh_reflection_mirror_tip) (ixnums 2))` THEN
  SUBGOAL_THEN `(Lb:((real^2)option)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
                (Eg:((real^2)option)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW;
     TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n. &N * M < &n * ((p:(real^2)layout#(idx->A)->real) x -
                       (p y + &a * rh_reflection_mirror_wid (k:A ring) p S +
                        &b * M))`
  (X_CHOOSE_TAC `n:num`) THENL
   [MP_TAC(SPEC `&N * M / ((p:(real^2)layout#(idx->A)->real) x -
                       (p y + &a * rh_reflection_mirror_wid (k:A ring) p S +
                        &b * M)) + &1` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[REAL_LT_LDIV_EQ];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `tr_schanuel_tensor_price_obj_res (k:A ring)
      (tr_schanuel_tensor_price_obj_mul k
         (tr_schanuel_tensor_price_obj_pow k
            (tr_schanuel_tensor_price_obj_mul k
               (tr_schanuel_tensor_price_obj_mul k
                  (tr_schanuel_tensor_price_obj_map k SOME (y:(real^2)layout#(idx->A)))
                  (tr_schanuel_tensor_price_obj_pow k Lb a))
               (tr_schanuel_tensor_price_obj_pow k Eg b)) n)
         (tr_schanuel_tensor_price_obj_pow k Eg N))
      (tr_schanuel_tensor_price_obj_mul k
         (tr_schanuel_tensor_price_obj_pow k
            (tr_schanuel_tensor_price_obj_map k SOME (x:(real^2)layout#(idx->A))) n)
         (tr_schanuel_tensor_price_obj_one k))`
  MP_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_POW;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ONE; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO;
      TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_NE; TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS;
      CARD_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RID; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; GSYM TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_POW;
    RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_MUL_POW; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN;
    RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_POW_POW;
    GSYM TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC;
    GSYM RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_POW_ADD]) THEN
  (DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `ixpow (ixnums 2) (a * n)`;
    `ixpow (ixnums 2) (b * n + N)`;
    `tr_schanuel_tensor_price_obj_pow (k:A ring) (y:(real^2)layout#(idx->A)) n`;
    `tr_schanuel_tensor_price_obj_pow (k:A ring) (x:(real^2)layout#(idx->A)) n`]
    RH_REFLECTION_MIRROR_CAPACITY_CONTRACT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_WORDS;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_POW;
     TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_POW; TR_BASIC_FINITE_IXNUMS; FINITE_INSERT;
     FINITE_IMAGE; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN];
    DISCH_THEN(X_CHOOSE_THEN `v:idx->idx->A` STRIP_ASSUME_TAC)]) THEN
  (MAP_EVERY EXISTS_TAC [`ixpow (ixnums 2) (a * n)`; `ixpow (ixnums 2) (b * n + N)`;
                        `v:idx->idx->A`] THEN
  REWRITE_TAC[RH_REFLECTION_MIRROR_CAPACITY_CONTRACTION_WORDS] THEN
  ABBREV_TAC `Ctl = rh_reflection_mirror_capacity_controlled (k:A ring) S
                      (ixpow (ixnums 2) (a * n)) (ixpow (ixnums 2) (b * n + N)) v` THEN
  SUBGOAL_THEN `(Ctl:(real^2)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_reflection_mirror_capacity_controlled;
     TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw; RING_SUM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `b * n + N:num` LT_POW2_REFL) THEN ARITH_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO;
        TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(p:(real^2)layout#(idx->A)->real) (tr_schanuel_tensor_price_obj_pow k x n) <=
    p (tr_schanuel_tensor_price_obj_pow k y n) + p (Ctl:(real^2)layout#(idx->A))`
  MP_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RES; TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL_LE;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_POW; GSYM REAL_OF_NUM_MUL;
    GSYM REAL_OF_NUM_ADD] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o filter (fun th ->
    can (find_term ((=) `&N * M:real`)) (concl th))) THEN
  CONV_TAC REAL_ARITH));;
