(* ========================================================================= *)
(* Families of placed tensors indexed by assignments and sharing one layout, *)
(* their operations, simultaneous local simulation over a subring and        *)
(* droppable families.                                                       *)
(*                                                                           *)
(*   t:(real^2)layout#(idx->idx->A)    a family (the abbreviation beal_fam)  *)
(*   beal_cone_fam_lay t, _coeff t, _idx t   its layout, coefficients, index *)
(*                                     set                                   *)
(*   beal_cone_fam k X t               t is typed: its coefficients on X are *)
(*                                     in k                                  *)
(*   beal_cone_fam_comap t f, _map t f, _map_coeff t f                       *)
(*   beal_cone_fam_unit k, _atom a J f, _basis k D e, _view k V              *)
(*   beal_cone_fam_tmul k t u, _tpi k J t, _total k X t                      *)
(*   beal_cone_fam_sim k R X t u       simulation over R: one pure kernel    *)
(*                                     takes t to u at all assignments in X  *)
(*   beal_cone_fam_init k R X t        t is droppable: beal_cone_fam_sim     *)
(*                                     from t to the unit family             *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_layout.ml,                      *)
(* Tensor/rh_price_defs.ml).                                                 *)
(* - A family has a finite index set, a layout of the plane on it and        *)
(*   coefficients, for each assignment a tensor on the index set. The type   *)
(*   (real^2)layout carries its format, a finite set of idx, so a family is  *)
(*   the pair t = (layout, coefficients), its index set beal_cone_fam_idx t  *)
(*   is the format of the layout, and a quantifier over all families is a    *)
(*   quantifier over pairs.                                                  *)
(* - Coefficients are in a ring k:A ring; only the values at assignments in  *)
(*   X and indices in the format matter. beal_cone_fam k X t says that these *)
(*   values are in the carrier of k.                                         *)
(* - The subring R of beal_cone_fam_sim is a set R with R subring_of k in    *)
(*   the theorems; the kernel f is a function on the codes ixpair i j, pure  *)
(*   over the ring subring_generated k R (so the local factors and the       *)
(*   scalar lie in R, and so do the values of f on the format:               *)
(*   TR_TENSOR_LAYOUT_I_RES_PURE_IN_CARRIER). This is the simultaneous form  *)
(*   of tr_tensor_layout_i_res of Tensor/rh_price_i_res.ml (one kernel for   *)
(*   all assignments).                                                       *)
(* - Sums over the assignments or over an index set are ring_sum over the    *)
(*   set X or over the format (finite in all uses).                          *)
(* Inputs: Tensor/tr_tensor_layout_restrictions.ml,                          *)
(* Tensor/rh_price_view_expansion.ml through Beal/beal_prelude.ml;           *)
(* Tensor/rh_price_i_res_api.ml (not in the prelude; used by the proofs of   *)
(* BEAL_CONE_FAM_SIM_TRANS and BEAL_CONE_FAM_SIM_TMUL);                      *)
(* Beal/beal_cone_sector.ml.                                                 *)
(* The proofs of BEAL_CONE_FAM_SIM_PULL and BEAL_CONE_FAM_SIM_TMUL are the   *)
(* proofs of the ERH theorems for one tensor (TR_TENSOR_LAYOUT_I_RES_PULL,   *)
(* TR_TENSOR_LAYOUT_RES_TMUL) with the kernel chosen before the assignment:  *)
(* the ERH statements themselves give a kernel for each assignment           *)
(* separately and cannot be used.                                            *)
(* Typing lemmas, prefix BEAL_CONE_FAMILY_: _UNIT (the unit family is        *)
(* typed), _UNIT_IDX (its index set is {ixunit}), _COMAP, _MAP, _TMUL        *)
(* (comap, map and tmul of typed families are typed).                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Tensor/rh_price_i_res_api.ml";;
needs "Beal/beal_cone_sector.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The type of a family: a layout and coefficients.                          *)
new_type_abbrev("beal_fam",`:(real^2)layout#(idx->idx->A)`);;

let beal_cone_fam_lay = new_definition
 `beal_cone_fam_lay (t:beal_fam) = FST t`;;

let beal_cone_fam_coeff = new_definition
 `beal_cone_fam_coeff (t:beal_fam) = SND t`;;

let beal_cone_fam_idx = new_definition
 `beal_cone_fam_idx (t:beal_fam) =
    tr_tensor_layout_fmt (FST t)`;;

(* Typing: the coefficients of t on X are in the carrier of k *)
let beal_cone_fam = new_definition
 `beal_cone_fam (k:A ring) (X:idx->bool) (t:beal_fam) <=>
    !x i. x IN X /\ i IN beal_cone_fam_idx t
          ==> beal_cone_fam_coeff t x i IN ring_carrier k`;;

let beal_cone_fam_comap = new_definition
 `beal_cone_fam_comap (t:beal_fam) (f:idx->idx) =
    (beal_cone_fam_lay t,(\y. beal_cone_fam_coeff t (f y)))`;;

let beal_cone_fam_map = new_definition
 `beal_cone_fam_map (t:beal_fam) (f:real^2->real^2) =
    (tr_tensor_layout_map (beal_cone_fam_lay t) f,beal_cone_fam_coeff t)`;;

let beal_cone_fam_map_coeff = new_definition
 `beal_cone_fam_map_coeff (t:beal_fam) (f:A->B) =
    (beal_cone_fam_lay t,(\x i. f (beal_cone_fam_coeff t x i)))`;;

let beal_cone_fam_unit = new_definition
 `beal_cone_fam_unit (k:A ring) =
    ((tr_tensor_layout_subsingle {ixunit}:(real^2)layout),
     (\x:idx i:idx. ring_1 k))`;;

let beal_cone_fam_atom = new_definition
 `beal_cone_fam_atom (a:real^2) (J:idx->bool) (f:idx->idx->A) =
    (tr_tensor_layout_atom a J,(\x:idx i:idx. f i x))`;;

let beal_cone_fam_basis = new_definition
 `beal_cone_fam_basis (k:A ring) (D:(real^2)layout) (e:idx->idx) =
    (D,(\x:idx i:idx. if e x = i then ring_1 k else ring_0 k))`;;

let beal_cone_fam_view = new_definition
 `beal_cone_fam_view (k:A ring) (V:(real^2)view) =
    beal_cone_fam_basis k (rh_view_layout V) (rh_view_encode V)`;;

let beal_cone_fam_tmul = new_definition
 `beal_cone_fam_tmul (k:A ring) (t:beal_fam)
                     (u:beal_fam) =
    (tr_tensor_layout_prod (beal_cone_fam_lay t) (beal_cone_fam_lay u),
     (\x p. ring_mul k (beal_cone_fam_coeff t x (ixfst p))
                       (beal_cone_fam_coeff u x (ixsnd p))))`;;

let beal_cone_fam_tpi = new_definition
 `beal_cone_fam_tpi (k:A ring) (J:B->bool)
                    (t:B->beal_fam) =
    (tr_tensor_layout_pi J (\i. beal_cone_fam_lay (t i)),
     (\x p. ring_product k J
              (\i. beal_cone_fam_coeff (t i) x (ixapp J p i))))`;;

(* The total of a family: the sum of the coefficients over the assignments *)
let beal_cone_fam_total = new_definition
 `beal_cone_fam_total (k:A ring) (X:idx->bool)
                      (t:beal_fam) =
    \i. ring_sum k X (\x. beal_cone_fam_coeff t x i)`;;

(* Simulation: one pure kernel for all assignments *)
let beal_cone_fam_sim = new_definition
 `beal_cone_fam_sim (k:A ring) (R:A->bool) (X:idx->bool)
                    (t:beal_fam)
                    (u:beal_fam) <=>
    ?f. tr_tensor_layout_pure (subring_generated k R)
          (tr_tensor_layout_prod (beal_cone_fam_lay t) (beal_cone_fam_lay u))
          f /\
        (!x j. x IN X /\ j IN beal_cone_fam_idx u
               ==> beal_cone_fam_coeff u x j =
                   ring_sum k (beal_cone_fam_idx t)
                     (\i. ring_mul k (beal_cone_fam_coeff t x i)
                                     (f (ixpair i j))))`;;

let beal_cone_fam_init = new_definition
 `beal_cone_fam_init (k:A ring) (R:A->bool) (X:idx->bool)
                     (t:beal_fam) <=>
    beal_cone_fam_sim k R X t (beal_cone_fam_unit k)`;;

(* ------------------------------------------------------------------------- *)
(* Typing of the operations (prefix BEAL_CONE_FAMILY_).                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_FAMILY_UNIT = prove
 (`!(k:A ring) X. beal_cone_fam k X (beal_cone_fam_unit k)`,
  REWRITE_TAC[beal_cone_fam; beal_cone_fam_unit; beal_cone_fam_coeff;
              RING_1]);;

let BEAL_CONE_FAMILY_UNIT_IDX = prove
 (`!k:A ring. beal_cone_fam_idx (beal_cone_fam_unit k) = {ixunit}`,
  SIMP_TAC[beal_cone_fam_idx; beal_cone_fam_unit; TR_TENSOR_LAYOUT_REL_SUBSINGLE;
    FINITE_SING; IN_SING]);;

let BEAL_CONE_FAMILY_COMAP = prove
 (`!(k:A ring) X Y t f.
        beal_cone_fam k X t /\ (!y. y IN Y ==> f y IN X)
        ==> beal_cone_fam k Y (beal_cone_fam_comap t f)`,
  ASM_SMT_TAC[beal_cone_fam; beal_cone_fam_comap; beal_cone_fam_idx;
    beal_cone_fam_coeff; beal_cone_fam_lay]);;

let BEAL_CONE_FAMILY_MAP = prove
 (`!(k:A ring) X t f.
        beal_cone_fam k X t ==> beal_cone_fam k X (beal_cone_fam_map t f)`,
  REWRITE_TAC[beal_cone_fam; beal_cone_fam_map; beal_cone_fam_idx;
              beal_cone_fam_coeff; beal_cone_fam_lay;
              TR_TENSOR_LAYOUT_REL_MAP]);;

let BEAL_CONE_FAMILY_TMUL = prove
 (`!(k:A ring) X t u.
        beal_cone_fam k X t /\ beal_cone_fam k X u
        ==> beal_cone_fam k X (beal_cone_fam_tmul k t u)`,
  ASM_SIMP_TAC[beal_cone_fam; beal_cone_fam_tmul; beal_cone_fam_idx;
    beal_cone_fam_coeff; beal_cone_fam_lay; TR_TENSOR_LAYOUT_REL_PROD; RING_MUL;
    TR_BASIC_IXPROD_FST_SND]);;

(* ------------------------------------------------------------------------- *)
(* Simulation.                                                               *)
(* ------------------------------------------------------------------------- *)

(* Simulation is transitive. The proof follows TR_TENSOR_LAYOUT_I_RES_TRANS  *)
(* of Tensor/rh_price_i_res_api.ml (the same statement for one tensor): the  *)
(* kernel of the composite is the contraction of the two kernels over the    *)
(* format of the middle family, pure by TR_TENSOR_LAYOUT_PURE_PULL,          *)
(* _PURE_MUL and _PURE_CONTRACT.                                             *)
let BEAL_CONE_FAM_SIM_TRANS = prove
 (`!(k:A ring) R X t u v.
        beal_cone_fam k X t /\
        beal_cone_fam_sim k R X t u /\ beal_cone_fam_sim k R X u v
        ==> beal_cone_fam_sim k R X t v`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; beal_cone_fam_sim; beal_cone_fam;
              beal_cone_fam_idx; beal_cone_fam_lay; beal_cone_fam_coeff] THEN
  MAP_EVERY X_GEN_TAC
   [`L:(real^2)layout`; `ct:idx->idx->A`; `M:(real^2)layout`;
    `cu:idx->idx->A`; `N:(real^2)layout`; `cv:idx->idx->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `f:idx->A` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `g:idx->A` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC
   `\q. ring_sum k (tr_tensor_layout_fmt (M:(real^2)layout))
          (\y. ring_mul k ((f:idx->A) (ixpair (ixfst q) y))
                          ((g:idx->A) (ixpair y (ixsnd q))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
    EXISTS_TAC
     `\q. ring_sum (subring_generated (k:A ring) R)
            (tr_tensor_layout_fmt (M:(real^2)layout))
            (\y. ring_mul (subring_generated k R)
                   ((f:idx->A) (ixpair (ixfst q) y))
                   ((g:idx->A) (ixpair y (ixsnd q))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subring_generated (k:A ring) R`;
        `tr_tensor_layout_prod (L:(real^2)layout) N`; `M:(real^2)layout`;
        `\p. ring_mul (subring_generated (k:A ring) R)
               ((f:idx->A) (ixpair (ixfst (ixfst p)) (ixsnd p)))
               ((g:idx->A) (ixpair (ixsnd p) (ixsnd (ixfst p))))`]
       TR_TENSOR_LAYOUT_PURE_CONTRACT) THEN
      REWRITE_TAC[TR_BASIC_IXPAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THENL
       [EXISTS_TAC `tr_tensor_layout_prod (L:(real^2)layout) M`;
        EXISTS_TAC `tr_tensor_layout_prod (M:(real^2)layout) N`] THEN
      ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
        TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_LAYOUT_REL_IN];
      REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD;
                  TR_BASIC_IXPAIR] THEN
      MAP_EVERY X_GEN_TAC [`x:idx`; `z:idx`] THEN STRIP_TAC THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_I_RES_MUL_LEMMA] THEN
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_I_RES_SUM_LEMMA; RING_MUL;
        TR_TENSOR_LAYOUT_I_RES_MUL_LEMMA; TR_TENSOR_LAYOUT_I_RES_PURE_IN_CARRIER;
          TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:idx`; `z:idx`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (M:(real^2)layout))
      (\y. ring_sum k (tr_tensor_layout_fmt (L:(real^2)layout))
             (\x. ring_mul k ((ct:idx->idx->A) a x)
                    (ring_mul k ((f:idx->A) (ixpair x y))
                                ((g:idx->A) (ixpair y z)))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_RMUL; RING_MUL; TR_TENSOR_LAYOUT_FINITE;
     RING_MUL_ASSOC; TR_TENSOR_LAYOUT_I_RES_PURE_IN_CARRIER;
       TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; RING_SUM_EQ; RING_SUM_LMUL;
    TR_TENSOR_LAYOUT_I_RES_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
    TR_BASIC_IXPAIR_IN_IXPROD]);;

let BEAL_CONE_FAM_SIM_PULL = prove
 (`!(k:A ring) R X t u e.
        R subring_of k /\ beal_cone_fam k X t /\
        tr_tensor_layout_local (beal_cone_fam_lay u) (beal_cone_fam_lay t) e /\
        (!x j. x IN X /\ j IN beal_cone_fam_idx u
               ==> beal_cone_fam_coeff u x j = beal_cone_fam_coeff t x (e j))
        ==> beal_cone_fam_sim k R X t u`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; beal_cone_fam_sim; beal_cone_fam;
              beal_cone_fam_idx; beal_cone_fam_lay; beal_cone_fam_coeff] THEN
  MAP_EVERY X_GEN_TAC
   [`L:(real^2)layout`; `ct:idx->idx->A`; `M:(real^2)layout`;
    `cu:idx->idx->A`; `e:idx->idx`] THEN
  STRIP_TAC THEN
  EXISTS_TAC `\p. if ixfst p = (e:idx->idx) (ixsnd p) then ring_1 k
                  else ring_0 (k:A ring)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (k:A ring) R`;
                   `tr_tensor_layout_prod (L:(real^2)layout) M`;
                   `L:(real^2)layout`;
                   `ixfst`; `\p. (e:idx->idx) (ixsnd p)`]
      TR_TENSOR_LAYOUT_PURE_EQ) THEN
    REWRITE_TAC[SUBRING_GENERATED; TR_TENSOR_LAYOUT_LOCAL_FST] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_COMP; TR_TENSOR_LAYOUT_LOCAL_SND];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; RING_SUM_MUL_DELTA; TR_TENSOR_LAYOUT_LOCAL_IN]);;

let BEAL_CONE_FAM_SIM_REFL = prove
 (`!(k:A ring) R X t.
        R subring_of k /\ beal_cone_fam k X t ==> beal_cone_fam_sim k R X t t`,
  ASM_SMT_TAC[BEAL_CONE_FAM_SIM_PULL; TR_TENSOR_LAYOUT_LOCAL_ID]);;

let BEAL_CONE_FAM_SIM_COMAP = prove
 (`!(k:A ring) R X Y t u f.
        beal_cone_fam_sim k R X t u /\ (!y. y IN Y ==> f y IN X)
        ==> beal_cone_fam_sim k R Y (beal_cone_fam_comap t f)
                                    (beal_cone_fam_comap u f)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_fam_sim; beal_cone_fam_comap; beal_cone_fam_idx;
              beal_cone_fam_lay; beal_cone_fam_coeff] THEN
  ASM_SMT_TAC[]);;

let BEAL_CONE_FAM_SIM_MAP = prove
 (`!(k:A ring) R X t u f.
        beal_cone_fam_sim k R X t u
        ==> beal_cone_fam_sim k R X (beal_cone_fam_map t f)
                                    (beal_cone_fam_map u f)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_fam_sim; beal_cone_fam_map; beal_cone_fam_idx;
    beal_cone_fam_lay; beal_cone_fam_coeff; TR_TENSOR_LAYOUT_REL_MAP;
    GSYM TR_TENSOR_LAYOUT_MAP_PROD] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_MAP]);;

let BEAL_CONE_FAM_SIM_TMUL = prove
 (`!(k:A ring) R X t u v w.
        R subring_of k /\
        beal_cone_fam k X t /\ beal_cone_fam k X v /\
        beal_cone_fam_sim k R X t u /\ beal_cone_fam_sim k R X v w
        ==> beal_cone_fam_sim k R X (beal_cone_fam_tmul k t v)
                                    (beal_cone_fam_tmul k u w)`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; beal_cone_fam_sim; beal_cone_fam;
              beal_cone_fam_tmul; beal_cone_fam_idx; beal_cone_fam_lay;
              beal_cone_fam_coeff] THEN
  MAP_EVERY X_GEN_TAC
   [`L:(real^2)layout`; `ct:idx->idx->A`; `M:(real^2)layout`;
    `cu:idx->idx->A`; `L':(real^2)layout`; `cv:idx->idx->A`;
    `M':(real^2)layout`; `cw:idx->idx->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `f:idx->A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `g:idx->A` STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC
   `\p. ring_mul k ((f:idx->A) (ixpair (ixfst (ixfst p)) (ixfst (ixsnd p))))
                   ((g:idx->A) (ixpair (ixsnd (ixfst p)) (ixsnd (ixsnd p))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (k:A ring) R`;
      `tr_tensor_layout_prod
         (tr_tensor_layout_prod (L:(real^2)layout) L')
         (tr_tensor_layout_prod (M:(real^2)layout) M')`;
      `\p. (f:idx->A) (ixpair (ixfst (ixfst p)) (ixfst (ixsnd p)))`;
      `\p. (g:idx->A) (ixpair (ixsnd (ixfst p)) (ixsnd (ixsnd p)))`]
     TR_TENSOR_LAYOUT_PURE_MUL) THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_I_RES_MUL_LEMMA] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THENL
     [EXISTS_TAC `tr_tensor_layout_prod (L:(real^2)layout) M`;
      EXISTS_TAC `tr_tensor_layout_prod (L':(real^2)layout) M'`] THEN
    ASM_REWRITE_TAC[] THEN TR_TENSOR_LAYOUT_LOCAL_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:idx` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD] THEN
  MAP_EVERY X_GEN_TAC [`y:idx`; `y':idx`] THEN STRIP_TAC THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN
   `(!i. i IN tr_tensor_layout_fmt (L:(real^2)layout)
         ==> (f:idx->A) (ixpair i y) IN ring_carrier k) /\
    (!i. i IN tr_tensor_layout_fmt (L':(real^2)layout)
         ==> (g:idx->A) (ixpair i y') IN ring_carrier k) /\
    (!i. i IN tr_tensor_layout_fmt (L:(real^2)layout)
         ==> (ct:idx->idx->A) x i IN ring_carrier k) /\
    (!i. i IN tr_tensor_layout_fmt (L':(real^2)layout)
         ==> (cv:idx->idx->A) x i IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_I_RES_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
     TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; TR_BASIC_IXPAIR; RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (L:(real^2)layout))
      (\i. ring_mul k (ring_mul k ((ct:idx->idx->A) x i)
                                  ((f:idx->A) (ixpair i y)))
             (ring_sum k (tr_tensor_layout_fmt (L':(real^2)layout))
                (\i'. ring_mul k ((cv:idx->idx->A) x i')
                                 ((g:idx->A) (ixpair i' y')))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_RMUL; RING_SUM; RING_MUL; TR_TENSOR_LAYOUT_FINITE];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL; TR_TENSOR_LAYOUT_FINITE] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i':idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  RING_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Droppable families.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_FAM_INIT_UNIT = prove
 (`!(k:A ring) R X.
        R subring_of k ==> beal_cone_fam_init k R X (beal_cone_fam_unit k)`,
  ASM_SMT_TAC[beal_cone_fam_init; BEAL_CONE_FAM_SIM_REFL; BEAL_CONE_FAMILY_UNIT]);;

let BEAL_CONE_FAM_INIT_COORD = prove
 (`!(k:A ring) R X t i.
        R subring_of k /\ beal_cone_fam k X t /\ i IN beal_cone_fam_idx t /\
        (!x. x IN X ==> beal_cone_fam_coeff t x i = ring_1 k)
        ==> beal_cone_fam_init k R X t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_fam_init] THEN
  MATCH_MP_TAC BEAL_CONE_FAM_SIM_PULL THEN
  EXISTS_TAC `\j:idx. (i:idx)` THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_CONST;
    beal_cone_fam_lay; beal_cone_fam_idx; beal_cone_fam_unit;
      beal_cone_fam_coeff]);;

let BEAL_CONE_FAM_INIT_TMUL = prove
 (`!(k:A ring) R X t u.
        R subring_of k /\ beal_cone_fam k X t /\ beal_cone_fam k X u /\
        beal_cone_fam_init k R X t /\ beal_cone_fam_init k R X u
        ==> beal_cone_fam_init k R X (beal_cone_fam_tmul k t u)`,
  REWRITE_TAC[beal_cone_fam_init] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CONE_FAM_SIM_TRANS THEN
  EXISTS_TAC
   `beal_cone_fam_tmul k (beal_cone_fam_unit k)
                         (beal_cone_fam_unit (k:A ring))` THEN
  ASM_SIMP_TAC[BEAL_CONE_FAMILY_TMUL; BEAL_CONE_FAM_SIM_TMUL;
    GSYM beal_cone_fam_init] THEN
  MATCH_MP_TAC BEAL_CONE_FAM_INIT_COORD THEN
  EXISTS_TAC `ixpair ixunit ixunit` THEN
  ASM_SIMP_TAC[BEAL_CONE_FAMILY_TMUL; BEAL_CONE_FAMILY_UNIT; beal_cone_fam_tmul;
    beal_cone_fam_idx; beal_cone_fam_lay; beal_cone_fam_coeff;
    TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR] THEN
  ASM_SMT_TAC[beal_cone_fam_idx; BEAL_CONE_FAMILY_UNIT_IDX; beal_cone_fam_unit;
    RING_MUL_LID; RING_1]);;

let BEAL_CONE_FAM_INIT_COMAP = prove
 (`!(k:A ring) R X Y t f.
        beal_cone_fam_init k R X t /\ (!y. y IN Y ==> f y IN X)
        ==> beal_cone_fam_init k R Y (beal_cone_fam_comap t f)`,
  REWRITE_TAC[beal_cone_fam_init] THEN REPEAT STRIP_TAC THEN
  MP_TAC(INST [`beal_cone_fam_unit (k:A ring)`,`u:beal_fam`]
    (SPEC_ALL BEAL_CONE_FAM_SIM_COMAP)) THEN
  ASM_SIMP_TAC[beal_cone_fam_comap; beal_cone_fam_unit; beal_cone_fam_lay;
    beal_cone_fam_coeff]);;

let BEAL_CONE_FAM_INIT_MAP = prove
 (`!(k:A ring) R X t f.
        R subring_of k /\ beal_cone_fam k X t /\ beal_cone_fam_init k R X t
        ==> beal_cone_fam_init k R X (beal_cone_fam_map t f)`,
  REWRITE_TAC[beal_cone_fam_init] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_CONE_FAM_SIM_TRANS THEN
  EXISTS_TAC `beal_cone_fam_map (beal_cone_fam_unit (k:A ring)) f` THEN
  ASM_SMT_TAC[BEAL_CONE_FAMILY_MAP; BEAL_CONE_FAM_SIM_MAP; beal_cone_fam_init;
    BEAL_CONE_FAM_INIT_COORD; BEAL_CONE_FAMILY_UNIT; beal_cone_fam_map;
    beal_cone_fam_idx; beal_cone_fam_lay; beal_cone_fam_coeff;
    TR_TENSOR_LAYOUT_REL_MAP; BEAL_CONE_FAMILY_UNIT_IDX; beal_cone_fam_unit]);;

(* Local reindexing gives simulation both ways *)
let BEAL_CONE_FAM_SIM_EQUIV = prove
 (`!(k:A ring) R X t u e.
        R subring_of k /\ beal_cone_fam k X t /\ beal_cone_fam k X u /\
        BIJ e (beal_cone_fam_idx t) (beal_cone_fam_idx u) /\
        (!a i j. i IN beal_cone_fam_idx t /\ j IN beal_cone_fam_idx t
                 ==> (tr_tensor_layout_rel (beal_cone_fam_lay t) a i j <=>
                      tr_tensor_layout_rel (beal_cone_fam_lay u) a (e i) (e j))) /\
        (!x i. x IN X /\ i IN beal_cone_fam_idx t
               ==> beal_cone_fam_coeff t x i = beal_cone_fam_coeff u x (e i))
        ==> beal_cone_fam_sim k R X t u /\ beal_cone_fam_sim k R X u t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
    REWRITE_TAC[SURJ] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[SURJECTIVE_ON_RIGHT_INVERSE] THEN
    DISCH_THEN(X_CHOOSE_TAC `e':idx->idx`) THEN
    MATCH_MP_TAC BEAL_CONE_FAM_SIM_PULL THEN EXISTS_TAC `e':idx->idx` THEN
    ASM_SMT_TAC[tr_tensor_layout_local; beal_cone_fam_lay; beal_cone_fam_idx;
      TR_TENSOR_LAYOUT_REL_IN];
    ASM_SMT_TAC[BEAL_CONE_FAM_SIM_PULL; tr_tensor_layout_local; beal_cone_fam_lay;
      beal_cone_fam_idx; TR_TENSOR_LAYOUT_REL_IN]]);;

type_invention_error := false;;
