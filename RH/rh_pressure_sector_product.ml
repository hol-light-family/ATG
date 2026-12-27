(* ========================================================================= *)
(* Pressure adds under tensor products (RH_GRADED_PRESSURE_PROD). The        *)
(* sector costs of a product add (RH_GRADED_COST_PROD); for the lower bound  *)
(* the two sides may use powers of different lengths, synchronized by        *)
(* repetition (the kernel argument).                                         *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_law.ml,                                   *)
(* RH/rh_pressure_sector_kernel.ml).                                         *)
(*  - A plane price is the value function P with rh_plane_price k v P. The   *)
(*    product of a and b is rh_graded_prod k a b; a degree of the product    *)
(*    is d IN rh_graded_degrees (rh_graded_prod k a b), and                  *)
(*    rh_graded_split d is the pair of its parts for a and b; costs (real    *)
(*    option, NONE the bottom element) are added by rh_bot_add.              *)
(*  - RH_GRADED_PRESSURE_PROD is the first conjunct of rh_graded_laws.       *)
(*  - Internal: RH_GRADED_PRODUCT_..., among them RH_GRADED_PRODUCT_SECTOR   *)
(*    (the sectors and rates of a product), RH_GRADED_PRODUCT_DEG_REL (the   *)
(*    degree relations of a product) and the index maps                      *)
(*    RH_GRADED_PRODUCT_SPLIT_MAP and _MERGE_MAP.                            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_law.ml";;
needs "RH/rh_pressure_sector_kernel.ml";;
needs "RH/rh_pressure_sector_rate.ml";;
needs "RH/rh_pressure_sector_presentation.ml";;
needs "Tensor/rh_price_view_api.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_GRADED_PRODUCT_IXPROD_EQ = prove
 (`!X Y x y. x IN ixprod X Y /\ y IN ixprod X Y
             ==> (x = y <=> ixfst x = ixfst y /\ ixsnd x = ixsnd y)`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR]);;

let RH_GRADED_PRODUCT_FORALL_IXSUM = prove
 (`!X Y (P:idx->bool).
        (!x. x IN ixsum X Y ==> P x) <=>
        (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_GRADED_PRODUCT_DEG_REL = prove
 (`!(k:A ring) a b s d e.
        rh_graded_deg_rel (rh_graded_prod k a b) s d e <=>
        rh_graded_deg_rel a s (FST (rh_graded_split d)) (FST (rh_graded_split e)) /\
        rh_graded_deg_rel b s (SND (rh_graded_split d)) (SND (rh_graded_split e))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_graded_deg_rel; rh_graded_prod; rh_graded_x; rh_graded_i; rh_graded_row;
    rh_graded_tap; rh_graded_split; IMP_CONJ; RH_GRADED_PRODUCT_FORALL_IXSUM; TR_BASIC_IXCASE] THEN
  CONV_TAC TAUT);;

let RH_GRADED_PRODUCT_WORD_SPLIT = prove
 (`!Xa Xb Ia Ib n d w.
     d IN rh_graded_degs (ixsum Xa Xb) (ixsum Ia Ib) /\
     w IN rh_graded_word rh_graded_deg_add n d
     ==> (\i. FST (rh_graded_split (w i))) IN
         rh_graded_word rh_graded_deg_add n (FST (rh_graded_split d)) /\
         (\i. SND (rh_graded_split (w i))) IN
         rh_graded_word rh_graded_deg_add n (SND (rh_graded_split d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Xa:idx->bool`; `Xb:idx->bool`; `Ia:idx->bool`; `Ib:idx->bool`]
               RH_GRADED_SPLIT) THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
      [`ixsum Xa Xb:idx->bool`; `ixsum Ia Ib:idx->bool`; `Xa:idx->bool`;
       `Ia:idx->bool`; `\d:(idx->num)#(idx->num). FST (rh_graded_split d)`;
       `n:num`; `d:(idx->num)#(idx->num)`; `w:num->(idx->num)#(idx->num)`]
      RH_GRADED_WORD_CONGR_IN));
    MP_TAC(BETA_RULE(ISPECL
      [`ixsum Xa Xb:idx->bool`; `ixsum Ia Ib:idx->bool`; `Xb:idx->bool`;
       `Ib:idx->bool`; `\d:(idx->num)#(idx->num). SND (rh_graded_split d)`;
       `n:num`; `d:(idx->num)#(idx->num)`; `w:num->(idx->num)#(idx->num)`]
      RH_GRADED_WORD_CONGR_IN))] THEN
  ASM_SIMP_TAC[]);;

let RH_GRADED_PRODUCT_SPLIT_INJ = prove
 (`!Xa Xb Ia Ib x y.
     x IN rh_graded_degs (ixsum Xa Xb) (ixsum Ia Ib) /\
     y IN rh_graded_degs (ixsum Xa Xb) (ixsum Ia Ib) /\
     FST (rh_graded_split x) = FST (rh_graded_split y) /\
     SND (rh_graded_split x) = SND (rh_graded_split y)
     ==> x = y`,
  ASM_SMT_TAC[RH_GRADED_SPLIT]);;

let RH_GRADED_PRODUCT_WORD_MERGE = prove
 (`!Xa Xb Ia Ib n d1 d2 w1 w2.
     d1 IN rh_graded_degs Xa Ia /\ d2 IN rh_graded_degs Xb Ib /\
     w1 IN rh_graded_word rh_graded_deg_add n d1 /\
     w2 IN rh_graded_word rh_graded_deg_add n d2
     ==> (\i. rh_graded_split_symm Xa Xb Ia Ib (w1 i,w2 i)) IN
         rh_graded_word rh_graded_deg_add n
           (rh_graded_split_symm Xa Xb Ia Ib (d1,d2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Xa:idx->bool`; `Xb:idx->bool`; `Ia:idx->bool`; `Ib:idx->bool`]
               RH_GRADED_SPLIT) THEN
  STRIP_TAC THEN
  REWRITE_TAC[rh_graded_word; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_GRADED_PRODUCT_SPLIT_INJ THEN
    MAP_EVERY EXISTS_TAC [`Xa:idx->bool`; `Xb:idx->bool`; `Ia:idx->bool`; `Ib:idx->bool`] THEN
    ASM_SIMP_TAC[RH_GRADED_WORD_LETTER_LEMMA] THEN
    SUBGOAL_THEN
     `(w1:num->(idx->num)#(idx->num)) i = ((\x:idx. 0),(\i:idx. 0)) /\
      (w2:num->(idx->num)#(idx->num)) i = ((\x:idx. 0),(\i:idx. 0))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `w1 IN rh_graded_word rh_graded_deg_add n (d1:(idx->num)#(idx->num))` THEN
      UNDISCH_TAC `w2 IN rh_graded_word rh_graded_deg_add n (d2:(idx->num)#(idx->num))` THEN
      ASM_SIMP_TAC[rh_graded_word; IN_ELIM_THM; RH_GRADED_DEG_ADD_MONOIDAL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_GRADED_DEG_ADD_MONOIDAL] THEN
    MP_TAC(ISPECL [`ixsum Xa Xb:idx->bool`; `ixsum Ia Ib:idx->bool`]
                  RH_GRADED_DEGS_ADD_CLOSED) THEN
    ASM_SIMP_TAC[rh_graded_deg_zero; rh_graded_split];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
      [`ixsum Xa Xb:idx->bool`; `ixsum Ia Ib:idx->bool`; `Xa:idx->bool`;
       `Ia:idx->bool`; `\d:(idx->num)#(idx->num). FST (rh_graded_split d)`]
      RH_GRADED_ADD_HOM_ITERATE)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`{i:num | i < n}`;
     `\i. rh_graded_split_symm Xa Xb Ia Ib
            ((w1:num->(idx->num)#(idx->num)) i,(w2:num->(idx->num)#(idx->num)) i)`] o
             CONJUNCT2) THEN
  MP_TAC(BETA_RULE(ISPECL
      [`ixsum Xa Xb:idx->bool`; `ixsum Ia Ib:idx->bool`; `Xb:idx->bool`;
       `Ib:idx->bool`; `\d:(idx->num)#(idx->num). SND (rh_graded_split d)`]
      RH_GRADED_ADD_HOM_ITERATE)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`{i:num | i < n}`;
     `\i. rh_graded_split_symm Xa Xb Ia Ib
            ((w1:num->(idx->num)#(idx->num)) i,(w2:num->(idx->num)#(idx->num)) i)`] o
             CONJUNCT2) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; ETA_AX; RH_GRADED_WORD_LETTER_LEMMA] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `w1 IN rh_graded_word rh_graded_deg_add n (d1:(idx->num)#(idx->num))` THEN
  UNDISCH_TAC `w2 IN rh_graded_word rh_graded_deg_add n (d2:(idx->num)#(idx->num))` THEN
  REWRITE_TAC[rh_graded_word; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let RH_GRADED_PRODUCT_PARTS = prove
 (`!(k:A ring) a b.
     rh_graded_x (rh_graded_prod k a b) = ixsum (rh_graded_x a) (rh_graded_x b) /\
     rh_graded_i (rh_graded_prod k a b) = ixsum (rh_graded_i a) (rh_graded_i b) /\
     rh_graded_l (rh_graded_prod k a b) = ixprod (rh_graded_l a) (rh_graded_l b) /\
     rh_graded_label (rh_graded_prod k a b) =
     rh_view_prod (rh_graded_label a) (rh_graded_label b) /\
     (!l d. rh_graded_coeff (rh_graded_prod k a b) l d =
            ring_mul k (rh_graded_coeff a (ixfst l) (FST (rh_graded_split d)))
                       (rh_graded_coeff b (ixsnd l) (SND (rh_graded_split d)))) /\
     (!d. rh_graded_score (rh_graded_prod k a b) d =
          rh_graded_score a (FST (rh_graded_split d)) +
          rh_graded_score b (SND (rh_graded_split d)))`,
  REWRITE_TAC[rh_graded_prod; rh_graded_x; rh_graded_i; rh_graded_l;
              rh_graded_label; rh_graded_coeff; rh_graded_score; RH_VIEW_REL_PROD]);;

let RH_GRADED_PRODUCT_SPLIT_MAP = prove
 (`!(k:A ring) a b n d.
     rh_graded k a /\ rh_graded k b /\
     d IN rh_graded_degrees (rh_graded_prod k a b)
     ==> ?e. !z. z IN rh_graded_indices (rh_graded_l (rh_graded_prod k a b)) (rh_graded_x (rh_graded_prod k a b))
                    (rh_graded_i (rh_graded_prod k a b)) n d
                 ==> e z IN ixprod (rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a) n
                   (FST (rh_graded_split d)))
                                   (rh_graded_indices (rh_graded_l b) (rh_graded_x b) (rh_graded_i b) n
                   (SND (rh_graded_split d))) /\
                     ixfst (e z) IN rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a) n
                   (FST (rh_graded_split d)) /\
                     ixsnd (e z) IN rh_graded_indices (rh_graded_l b) (rh_graded_x b) (rh_graded_i b) n
                   (SND (rh_graded_split d)) /\
                     (!i. i < n
                          ==> ixapp {j | j < n} (ixfst (ixfst (e z))) i =
                              ixfst (ixapp {j | j < n} (ixfst z) i) /\
                              ixapp {j | j < n} (ixfst (ixsnd (e z))) i =
                              ixsnd (ixapp {j | j < n} (ixfst z) i) /\
                              rh_graded_decode a (ixapp {j | j < n} (ixsnd (ixfst (e z))) i) =
                              FST (rh_graded_split (rh_graded_decode (rh_graded_prod k a b) (ixapp {j | j < n} (ixsnd z) i))) /\
                              rh_graded_decode b (ixapp {j | j < n} (ixsnd (ixsnd (e z))) i) =
                              SND (rh_graded_split (rh_graded_decode (rh_graded_prod k a b) (ixapp {j | j < n} (ixsnd z) i))) /\
                              ixpair (ixfst (ixapp {j | j < n} (ixfst z) i))
                                     (ixsnd (ixapp {j | j < n} (ixfst z) i)) =
                              ixapp {j | j < n} (ixfst z) i /\
                              rh_graded_split_symm (rh_graded_x a) (rh_graded_x b) (rh_graded_i a) (rh_graded_i b)
                                (rh_graded_split (rh_graded_decode (rh_graded_prod k a b) (ixapp {j | j < n} (ixsnd z) i))) = rh_graded_decode (rh_graded_prod k a b) (ixapp {j | j < n} (ixsnd z) i) /\
                              ixfst (ixapp {j | j < n} (ixfst z) i) IN rh_graded_l a /\
                              ixsnd (ixapp {j | j < n} (ixfst z) i) IN rh_graded_l b /\
                              ixapp {j | j < n} (ixfst z) i IN
                              ixprod (rh_graded_l a) (rh_graded_l b) /\
                              FST (rh_graded_split (rh_graded_decode (rh_graded_prod k a b) (ixapp {j | j < n} (ixsnd z) i))) IN rh_graded_degrees a /\
                              SND (rh_graded_split (rh_graded_decode (rh_graded_prod k a b) (ixapp {j | j < n} (ixsnd z) i))) IN rh_graded_degrees b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?e:idx->idx. !z. e z = ixpair
           (ixpair (ixfun {i | i < (n:num)} (\i. ixfst (ixapp {j | j < n} (ixfst z) i)))
                   (ixfun {i | i < n}
                      (\i. rh_graded_code (a:(A)rh_graded)
                             (FST (rh_graded_split
                                (rh_graded_decode (rh_graded_prod (k:A ring) a b)
                                   (ixapp {j | j < n} (ixsnd z) i)))))))
           (ixpair (ixfun {i | i < n} (\i. ixsnd (ixapp {j | j < n} (ixfst z) i)))
                   (ixfun {i | i < n}
                      (\i. rh_graded_code b
                             (SND (rh_graded_split
                                (rh_graded_decode (rh_graded_prod k a b)
                                   (ixapp {j | j < n} (ixsnd z) i)))))))`
  (X_CHOOSE_TAC `e:idx->idx`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; EXISTS_REFL]; ALL_TAC] THEN
  EXISTS_TAC `e:idx->idx` THEN X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  STRIP_ASSUME_TAC(MATCH_MP RH_GRADED_FINITE (CONJUNCT1(MATCH_MP RH_GRADED_PROD
    (CONJ (ASSUME `rh_graded (k:A ring) a`) (ASSUME `rh_graded (k:A ring) b`))))) THEN
  MP_TAC(ISPECL [`rh_graded_prod (k:A ring) a b`; `n:num`;
                 `d:(idx->num)#(idx->num)`; `z:idx`]
         RH_GRADED_PRES_INDICES_LETTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `!i. i < (n:num)
        ==> ixfst (ixapp {j | j < n} (ixfst z) i) IN rh_graded_l (a:(A)rh_graded) /\
            ixsnd (ixapp {j | j < n} (ixfst z) i) IN rh_graded_l (b:(A)rh_graded) /\
            ixpair (ixfst (ixapp {j | j < n} (ixfst z) i))
                   (ixsnd (ixapp {j | j < n} (ixfst z) i)) =
            ixapp {j | j < n} (ixfst z) i /\
            ixapp {j | j < n} (ixfst z) i IN ixprod (rh_graded_l a) (rh_graded_l b)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_PRODUCT_PARTS; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  MP_TAC(SPECL [`rh_graded_x (a:(A)rh_graded)`; `rh_graded_x (b:(A)rh_graded)`;
                `rh_graded_i (a:(A)rh_graded)`; `rh_graded_i (b:(A)rh_graded)`]
               RH_GRADED_SPLIT) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> FST (rh_graded_split ((w:num->(idx->num)#(idx->num)) i)) IN
            rh_graded_degrees (a:(A)rh_graded) /\
            SND (rh_graded_split (w i)) IN rh_graded_degrees (b:(A)rh_graded) /\
            rh_graded_split_symm (rh_graded_x a) (rh_graded_x b) (rh_graded_i a) (rh_graded_i b) (rh_graded_split (w i)) = w i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_degrees; RH_GRADED_PRODUCT_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\i. FST (rh_graded_split ((w:num->(idx->num)#(idx->num)) i))) IN
    rh_graded_word rh_graded_deg_add n (FST (rh_graded_split d)) /\
    (\i. SND (rh_graded_split (w i))) IN
    rh_graded_word rh_graded_deg_add n (SND (rh_graded_split d))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_PRODUCT_WORD_SPLIT; RH_GRADED_PRODUCT_PARTS; rh_graded_degrees];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT;
    IN_ELIM_THM; RH_GRADED_PRES_DECODE_CODE; rh_graded_indices; ixpow; TR_BASIC_IXFUN_IN_IXPI] THEN
  CONJ_TAC THEN
  REWRITE_TAC[rh_graded_word_codes; IN_IMAGE] THENL
   [EXISTS_TAC `\i. FST (rh_graded_split ((w:num->(idx->num)#(idx->num)) i))`;
    EXISTS_TAC `\i. SND (rh_graded_split ((w:num->(idx->num)#(idx->num)) i))`] THEN
  ASM_SIMP_TAC[rh_graded_word_code; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM;
    rh_graded_code]);;

let RH_GRADED_PRODUCT_MERGE_MAP = prove
 (`!(k:A ring) a b n d.
     rh_graded k a /\ rh_graded k b /\
     d IN rh_graded_degrees (rh_graded_prod k a b)
     ==> ?g. !y. y IN ixprod (rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a) n
                   (FST (rh_graded_split d)))
                             (rh_graded_indices (rh_graded_l b) (rh_graded_x b) (rh_graded_i b) n
                   (SND (rh_graded_split d)))
                 ==> g y IN rh_graded_indices (rh_graded_l (rh_graded_prod k a b)) (rh_graded_x (rh_graded_prod k a b))
                    (rh_graded_i (rh_graded_prod k a b)) n d /\
                     (!i. i < n
                          ==> ixapp {j | j < n} (ixfst (g y)) i =
                              ixpair (ixapp {j | j < n} (ixfst (ixfst y)) i)
                                     (ixapp {j | j < n} (ixfst (ixsnd y)) i) /\
                              rh_graded_decode (rh_graded_prod k a b)
                                (ixapp {j | j < n} (ixsnd (g y)) i) =
                              rh_graded_split_symm (rh_graded_x a) (rh_graded_x b) (rh_graded_i a) (rh_graded_i b)
                                (rh_graded_decode a (ixapp {j | j < n} (ixsnd (ixfst y)) i),
                                 rh_graded_decode b (ixapp {j | j < n} (ixsnd (ixsnd y)) i)) /\
                              rh_graded_split
                                (rh_graded_split_symm (rh_graded_x a) (rh_graded_x b) (rh_graded_i a) (rh_graded_i b)
                                  (rh_graded_decode a (ixapp {j | j < n} (ixsnd (ixfst y)) i),
                                   rh_graded_decode b (ixapp {j | j < n} (ixsnd (ixsnd y)) i))) =
                              (rh_graded_decode a (ixapp {j | j < n} (ixsnd (ixfst y)) i),
                               rh_graded_decode b (ixapp {j | j < n} (ixsnd (ixsnd y)) i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  STRIP_ASSUME_TAC(MATCH_MP RH_GRADED_FINITE (CONJUNCT1(MATCH_MP RH_GRADED_PROD
    (CONJ (ASSUME `rh_graded (k:A ring) a`) (ASSUME `rh_graded (k:A ring) b`))))) THEN
  MP_TAC(SPECL [`rh_graded_x (a:(A)rh_graded)`; `rh_graded_x (b:(A)rh_graded)`;
                `rh_graded_i (a:(A)rh_graded)`; `rh_graded_i (b:(A)rh_graded)`]
               RH_GRADED_SPLIT) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `FST (rh_graded_split d) IN rh_graded_degrees (a:(A)rh_graded) /\
    SND (rh_graded_split d) IN rh_graded_degrees (b:(A)rh_graded) /\
    rh_graded_split_symm (rh_graded_x a) (rh_graded_x b) (rh_graded_i a) (rh_graded_i b) (rh_graded_split d) = d`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_degrees; RH_GRADED_PRODUCT_PARTS];
    ALL_TAC] THEN
  EXISTS_TAC `\y. ixpair (ixfun {i | i < (n:num)}
                      (\i. ixpair (ixapp {j | j < n} (ixfst (ixfst y)) i)
                                  (ixapp {j | j < n} (ixfst (ixsnd y)) i)))
                  (ixfun {i | i < n}
                      (\i. rh_graded_code (rh_graded_prod (k:A ring) a b)
                             (rh_graded_split_symm (rh_graded_x a) (rh_graded_x b) (rh_graded_i a) (rh_graded_i b)
                               (rh_graded_decode (a:(A)rh_graded) (ixapp {j | j < n} (ixsnd (ixfst y)) i),
                                rh_graded_decode (b:(A)rh_graded) (ixapp {j | j < n} (ixsnd (ixsnd y)) i)))))` THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  MP_TAC(ISPECL [`a:(A)rh_graded`; `n:num`; `FST (rh_graded_split d)`; `ixfst y`]
         RH_GRADED_PRES_INDICES_LETTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:num->(idx->num)#(idx->num)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`b:(A)rh_graded`; `n:num`; `SND (rh_graded_split d)`; `ixsnd y`]
         RH_GRADED_PRES_INDICES_LETTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w2:num->(idx->num)#(idx->num)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `!i. rh_graded_split_symm (rh_graded_x a) (rh_graded_x b) (rh_graded_i a) (rh_graded_i b) ((w1:num->(idx->num)#(idx->num)) i,(w2:num->(idx->num)#(idx->num)) i) IN
        rh_graded_degrees (rh_graded_prod (k:A ring) a b) /\
        rh_graded_split (rh_graded_split_symm (rh_graded_x a) (rh_graded_x b) (rh_graded_i a) (rh_graded_i b) (w1 i,w2 i)) = (w1 i,w2 i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_degrees; RH_GRADED_PRODUCT_PARTS; RH_GRADED_WORD_LETTER_LEMMA];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM;
    RH_GRADED_PRES_DECODE_CODE; rh_graded_indices; TR_BASIC_IXPAIR_IN_IXPROD; ixpow;
    TR_BASIC_IXFUN_IN_IXPI] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_GRADED_PRODUCT_PARTS; TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  REWRITE_TAC[rh_graded_word_codes; IN_IMAGE] THEN
  EXISTS_TAC `\i. rh_graded_split_symm (rh_graded_x (a:(A)rh_graded)) (rh_graded_x (b:(A)rh_graded)) (rh_graded_i a) (rh_graded_i b) ((w1:num->(idx->num)#(idx->num)) i,
                        (w2:num->(idx->num)#(idx->num)) i)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_graded_word_code; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM;
      rh_graded_code];
    ASM_SMT_TAC[RH_GRADED_PRODUCT_WORD_MERGE; rh_graded_degrees]]);;

let RH_GRADED_COST_PROD = prove
 (`!(k:A ring) v P a b n d.
        rh_plane_price k v P /\ rh_graded k a /\ rh_graded k b /\
        d IN rh_graded_degrees (rh_graded_prod k a b)
        ==> rh_graded_cost k (rh_graded_prod k a b) P n d =
            rh_bot_add (rh_graded_cost k a P n (FST (rh_graded_split d)))
                       (rh_graded_cost k b P n (SND (rh_graded_split d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  STRIP_ASSUME_TAC(MATCH_MP RH_GRADED_FINITE (CONJUNCT1(MATCH_MP RH_GRADED_PROD
    (CONJ (ASSUME `rh_graded (k:A ring) a`) (ASSUME `rh_graded (k:A ring) b`))))) THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_plane_price; rh_price]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FST (rh_graded_split d) IN rh_graded_degrees (a:(A)rh_graded) /\
    SND (rh_graded_split d) IN rh_graded_degrees (b:(A)rh_graded)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_SPLIT; rh_graded_degrees; RH_GRADED_PRODUCT_PARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l dd. l IN rh_graded_l (a:(A)rh_graded) /\ dd IN rh_graded_degrees a
            ==> rh_graded_coeff a l dd IN ring_carrier (k:A ring)) /\
    (!l dd. l IN rh_graded_l (b:(A)rh_graded) /\ dd IN rh_graded_degrees b
            ==> rh_graded_coeff b l dd IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_degrees; rh_graded]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_GRADED_PRODUCT_SPLIT_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:idx->idx`) THEN
  MP_TAC(SPEC_ALL RH_GRADED_PRODUCT_MERGE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g:idx->idx`) THEN
  SUBGOAL_THEN
   `!z. z IN rh_graded_indices (rh_graded_l (rh_graded_prod (k:A ring) a b))
                    (rh_graded_x (rh_graded_prod k a b))
                    (rh_graded_i (rh_graded_prod k a b)) n d ==> (g:idx->idx) ((e:idx->idx) z) = z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_GRADED_PRES_INDICES_EXT THEN
    MAP_EVERY EXISTS_TAC [`rh_graded_prod (k:A ring) a b`; `n:num`;
                          `d:(idx->num)#(idx->num)`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ixprod (rh_graded_indices (rh_graded_l (a:(A)rh_graded)) (rh_graded_x a) (rh_graded_i a) n
                   (FST (rh_graded_split d))) (rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b) (rh_graded_i b) n
                   (SND (rh_graded_split d))) ==> (e:idx->idx) ((g:idx->idx) y) = y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
    MP_TAC(ISPECL [`rh_graded_indices (rh_graded_l (a:(A)rh_graded)) (rh_graded_x a) (rh_graded_i a)
      n
                   (FST (rh_graded_split d))`; `rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b) (rh_graded_i b) n
                   (SND (rh_graded_split d))`; `(e:idx->idx) ((g:idx->idx) y)`; `y:idx`]
           RH_GRADED_PRODUCT_IXPROD_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC RH_GRADED_PRES_INDICES_EXT THENL
     [MAP_EVERY EXISTS_TAC [`a:(A)rh_graded`; `n:num`; `FST (rh_graded_split d)`];
      MAP_EVERY EXISTS_TAC [`b:(A)rh_graded`; `n:num`; `SND (rh_graded_split d)`]] THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  REWRITE_TAC[rh_graded_cost] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                 `rh_graded_sector_view (a:(A)rh_graded) n (FST (rh_graded_split d))`;
                 `rh_graded_sector_view (b:(A)rh_graded) n (SND (rh_graded_split d))`;
                 `rh_graded_sector (k:A ring) a n (FST (rh_graded_split d))`;
                 `rh_graded_sector (k:A ring) b n (SND (rh_graded_split d))`]
         RH_PRICE_COST_TMUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_FINITE; rh_graded_sector; RING_PRODUCT];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RH_PRICE_COST_EQUIV THEN
  MAP_EVERY EXISTS_TAC [`v:A->real`; `e:idx->idx`] THEN
  ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_FINITE; RH_GRADED_SECTOR_VIEW_CARRIER;
               RH_VIEW_REL_PROD] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ; SURJ];
    REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP] THEN
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC `x IN rh_graded_indices (rh_graded_l (rh_graded_prod (k:A ring) a b))
                    (rh_graded_x (rh_graded_prod k a b))
                    (rh_graded_i (rh_graded_prod k a b)) n d /\ y IN rh_graded_indices (rh_graded_l (rh_graded_prod (k:A ring) a b))
                    (rh_graded_x (rh_graded_prod k a b))
                    (rh_graded_i (rh_graded_prod k a b)) n d` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_SIMP_TAC[RH_VIEW_REL_PROD;
        RH_GRADED_SECTOR_VIEW_CARRIER; RH_GRADED_PRES_SECTOR_VIEW_REL; RH_GRADED_PRODUCT_PARTS;
        RH_VIEW_REL_CENTER; GSYM rh_graded_l; RH_GRADED_PRODUCT_DEG_REL] THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[RH_GRADED_SECTOR_VIEW_CARRIER; RH_VIEW_REL_IN]];
    REWRITE_TAC[rh_graded_sector; RING_PRODUCT];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[rh_graded_sector; tr_tensor_tmul; RH_GRADED_PRODUCT_PARTS] THEN
    TRANS_TAC EQ_TRANS `ring_mul (k:A ring) (ring_product k {i | i < (n:num)} (\i. rh_graded_coeff
      (a:(A)rh_graded) (ixfst (ixapp {j | j < n} (ixfst x) i)) (FST (rh_graded_split
      (rh_graded_decode (rh_graded_prod k a b) (ixapp {j | j < n} (ixsnd x) i)))))) (ring_product k
      {i | i < n} (\i. rh_graded_coeff (b:(A)rh_graded) (ixsnd (ixapp {j | j < n} (ixfst x) i)) (SND
      (rh_graded_split (rh_graded_decode (rh_graded_prod k a b) (ixapp {j | j < n} (ixsnd x)
      i))))))` THEN
    CONJ_TAC THENL
     [BINOP_TAC THEN ASM_SMT_TAC[RING_PRODUCT_EQ];
      ASM_SIMP_TAC[RING_PRODUCT_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM]]]);;

let RH_GRADED_PRODUCT_EREAL_ADD_MONO = prove
 (`!x y s t. lib_ereal_le (lib_ereal x) s /\ lib_ereal_le (lib_ereal y) t
             ==> lib_ereal_le (lib_ereal (x + y)) (lib_ereal_add s t)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `s:lib_ereal` LIB_EREAL_CASES) THEN
  MP_TAC(SPEC_ALL LIB_EREAL_CASES) THEN
  ASM_SMT_TAC[LIB_EREAL_LE; lib_ereal_add]);;

let RH_GRADED_PRODUCT_NSMUL_IN = prove
 (`!(a:(A)rh_graded) m d.
        d IN rh_graded_degrees a
        ==> rh_graded_deg_nsmul m d IN rh_graded_degrees a`,
  ASM_SIMP_TAC[rh_graded_degrees; rh_graded_degs; IN_ELIM_THM; rh_graded_deg_nsmul; MULT_CLAUSES]);;

let RH_GRADED_PRODUCT_SPLIT_DEGREES = prove
 (`!(k:A ring) a b d.
        d IN rh_graded_degrees (rh_graded_prod k a b)
        ==> FST (rh_graded_split d) IN rh_graded_degrees a /\
            SND (rh_graded_split d) IN rh_graded_degrees b`,
  ASM_SMT_TAC[RH_GRADED_SPLIT; rh_graded_degrees; RH_GRADED_PRODUCT_PARTS]);;

let RH_GRADED_PRODUCT_SECTOR = prove
 (`!(k:A ring) v P a b n d.
        rh_plane_price k v P /\ rh_graded k a /\ rh_graded k b /\ 0 < n /\
        d IN rh_graded_degrees (rh_graded_prod k a b)
        ==> (rh_graded_sector_nonzero k (rh_graded_prod k a b) n d <=>
             rh_graded_sector_nonzero k a n (FST (rh_graded_split d)) /\
             rh_graded_sector_nonzero k b n (SND (rh_graded_split d))) /\
            (rh_graded_sector_nonzero k (rh_graded_prod k a b) n d
             ==> rh_graded_rate k (rh_graded_prod k a b) P n d =
                 rh_graded_rate k a P n (FST (rh_graded_split d)) +
                 rh_graded_rate k b P n (SND (rh_graded_split d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_graded_sector_nonzero (k:A ring) (rh_graded_prod k a b) n d <=>
    rh_graded_sector_nonzero k a n (FST (rh_graded_split d)) /\
    rh_graded_sector_nonzero k b n (SND (rh_graded_split d))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                  `rh_graded_prod (k:A ring) a b`; `n:num`;
                  `d:(idx->num)#(idx->num)`] RH_GRADED_COST_EQ_BOT) THEN
    MP_TAC(SPECL [`k:A ring`; `v:A->real`; `P:plane_price`; `a:(A)rh_graded`; `n:num`;
                  `FST (rh_graded_split d)`] RH_GRADED_COST_EQ_BOT) THEN
    MP_TAC(SPECL [`k:A ring`; `v:A->real`; `P:plane_price`; `b:(A)rh_graded`; `n:num`;
                  `SND (rh_graded_split d)`] RH_GRADED_COST_EQ_BOT) THEN
    ASM_SIMP_TAC[RH_GRADED_PROD; RH_GRADED_PRODUCT_SPLIT_DEGREES; RH_GRADED_COST_PROD] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o MATCH_MP (TAUT `(p <=> ~q) ==> (q <=> ~p)`))) THEN
    STRUCT_CASES_TAC(ISPEC `rh_graded_cost (k:A ring) a P n (FST (rh_graded_split d))`
                           (cases "option")) THEN
    STRUCT_CASES_TAC(ISPEC `rh_graded_cost (k:A ring) b P n (SND (rh_graded_split d))`
                           (cases "option")) THEN
    REWRITE_TAC[rh_bot_add; distinctness "option"];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->real`; `P:plane_price`; `rh_graded_prod (k:A ring) a b`; `n:num`;
                `d:(idx->num)#(idx->num)`] RH_GRADED_COST_EQ) THEN
  ASM_SIMP_TAC[RH_GRADED_PROD; RH_GRADED_COST_PROD] THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->real`; `P:plane_price`; `a:(A)rh_graded`; `n:num`;
                `FST (rh_graded_split d)`] RH_GRADED_COST_EQ) THEN
  ASM_SIMP_TAC[RH_GRADED_PRODUCT_SPLIT_DEGREES] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RH_GRADED_COST_EQ; RH_GRADED_PRODUCT_SPLIT_DEGREES; rh_bot_add;
    injectivity "option"; RH_GRADED_PRODUCT_PARTS] THEN
  SUBGOAL_THEN `~(&n = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let RH_GRADED_PRESSURE_PROD = prove
 (`!(k:A ring) v P a b.
        rh_plane_price k v P /\ rh_graded k a /\ rh_graded k b
        ==> rh_graded_pressure k (rh_graded_prod k a b) P =
            lib_ereal_add (rh_graded_pressure k a P)
                          (rh_graded_pressure k b P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM LIB_EREAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_PRESSURE_LE; RH_GRADED_PRODUCT_SPLIT_DEGREES; RH_GRADED_PRODUCT_SECTOR;
     RH_GRADED_PRODUCT_EREAL_ADD_MONO; RH_GRADED_RATE_LE_PRESSURE];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM LIB_EREAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC o MATCH_MP LIB_EREAL_DENSE) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP LIB_EREAL_ADD_SPLIT_LOWER) THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:real` (X_CHOOSE_THEN `y2:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `lib_ereal_le (lib_ereal (y1 + y2))
                 (rh_graded_pressure (k:A ring) (rh_graded_prod k a b) P)`
  MP_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[GSYM LIB_EREAL_NOT_LT]] THEN
  UNDISCH_TAC `lib_ereal_lt (lib_ereal y1) (rh_graded_pressure (k:A ring) a P)` THEN
  UNDISCH_TAC `lib_ereal_lt (lib_ereal y2) (rh_graded_pressure (k:A ring) b P)` THEN
  REWRITE_TAC[RH_GRADED_LT_PRESSURE_IFF; LIB_EREAL_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `ee:(idx->num)#(idx->num)` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `dd:(idx->num)#(idx->num)` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                `a:(A)rh_graded`; `m:num`; `n:num`; `dd:(idx->num)#(idx->num)`]
               RH_GRADED_REPEAT_RATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                `b:(A)rh_graded`; `n:num`; `m:num`; `ee:(idx->num)#(idx->num)`]
               RH_GRADED_REPEAT_RATE) THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`rh_graded_x (a:(A)rh_graded)`; `rh_graded_x (b:(A)rh_graded)`;
                `rh_graded_i (a:(A)rh_graded)`; `rh_graded_i (b:(A)rh_graded)`]
               RH_GRADED_SPLIT) THEN
  DISCH_THEN(MP_TAC o SPEC `(rh_graded_deg_nsmul m (dd:(idx->num)#(idx->num)),
                             rh_graded_deg_nsmul n (ee:(idx->num)#(idx->num)))` o
             CONJUNCT1 o CONJUNCT2) THEN
  ASM_SIMP_TAC[GSYM rh_graded_degrees; RH_GRADED_PRODUCT_NSMUL_IN;
    GSYM RH_GRADED_PRODUCT_PARTS] THEN
  ABBREV_TAC `f = rh_graded_split_symm (rh_graded_x (a:(A)rh_graded))
                    (rh_graded_x (b:(A)rh_graded)) (rh_graded_i a) (rh_graded_i b)
                    (rh_graded_deg_nsmul m (dd:(idx->num)#(idx->num)),
                     rh_graded_deg_nsmul n (ee:(idx->num)#(idx->num)))` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                `a:(A)rh_graded`; `b:(A)rh_graded`; `m * n:num`;
                `f:(idx->num)#(idx->num)`] RH_GRADED_PRODUCT_SECTOR) THEN
  ASM_REWRITE_TAC[LT_MULT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC LIB_EREAL_LE_TRANS THEN
  EXISTS_TAC `lib_ereal (rh_graded_rate (k:A ring) (rh_graded_prod k a b) P (m * n) f)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[LIB_EREAL_LE] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RH_GRADED_RATE_LE_PRESSURE THEN ASM_REWRITE_TAC[LT_MULT]]);;
