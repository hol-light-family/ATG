(* ========================================================================= *)
(* Reindexing labels and degree presentations, weakening the label           *)
(* holdings, discarding all but the low-weight face, and the degenerate      *)
(* case of arrays without degree legs, directly on sectors                   *)
(* (RH_GRADED_PRESSURE_REINDEX, _LABEL, _FACE, _FINITE).                     *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_rate.ml,                                  *)
(* RH/rh_pressure_sector_law.ml, RH/rh_pressure_sector_transform.ml).        *)
(*  - The map of words along a map g of degrees is rh_graded_word_congr g    *)
(*    (letterwise g); RH_GRADED_WORD_CONGR states that it is a bijection of  *)
(*    the word sets for an additive bijection g between degree sets.         *)
(*  - The statements of RH_GRADED_PRESSURE_REINDEX, _LABEL, _FACE and        *)
(*    _FINITE are those of the corresponding conjuncts of rh_graded_laws     *)
(*    (see RH/rh_pressure_sector_law.ml for the encodings), for a plane      *)
(*    price (rh_plane_price k v P). In RH_GRADED_PRESSURE_REINDEX g is a     *)
(*    bijection between the degree sets; in RH_GRADED_COST_FINITE the        *)
(*    n-fold multiple of a cost c is rh_bot_sum over i < n of c.             *)
(*  - Internal: RH_GRADED_PRES_REINDEX_MAP (the bijection of sector indices  *)
(*    along a bijection f of labels and an additive bijection g of degrees,  *)
(*    with its description letter by letter).                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_rate.ml";;
needs "RH/rh_pressure_sector_law.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_graded_word_congr = new_definition
 `rh_graded_word_congr (g:D->E) (w:num->D) = \i. g (w i)`;;

let RH_GRADED_DEGS_ADD_CLOSED = prove
 (`!(Xs:idx->bool) (Is:idx->bool).
        rh_graded_deg_zero IN rh_graded_degs Xs Is /\
        (!d e. d IN rh_graded_degs Xs Is /\ e IN rh_graded_degs Xs Is
               ==> rh_graded_deg_add d e IN rh_graded_degs Xs Is)`,
  ASM_SIMP_TAC[rh_graded_degs; IN_ELIM_THM; rh_graded_deg_zero; rh_graded_deg_add;
    rh_graded_prod_op; rh_graded_fun_op; ADD_CLAUSES]);;

let RH_GRADED_ADD_HOM_ITERATE = prove
 (`!(Xs:idx->bool) (Is:idx->bool) (Ys:idx->bool) (Js:idx->bool) g.
        (!d. d IN rh_graded_degs Xs Is ==> g d IN rh_graded_degs Ys Js) /\
        (!d e. d IN rh_graded_degs Xs Is /\ e IN rh_graded_degs Xs Is
               ==> g (rh_graded_deg_add d e) = rh_graded_deg_add (g d) (g e))
        ==> g rh_graded_deg_zero = rh_graded_deg_zero /\
            !s (f:num->(idx->num)#(idx->num)).
              FINITE s /\ (!i. i IN s ==> f i IN rh_graded_degs Xs Is)
              ==> iterate rh_graded_deg_add s f IN rh_graded_degs Xs Is /\
                  g (iterate rh_graded_deg_add s f) =
                  iterate rh_graded_deg_add s (\i. g (f i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONJUNCT2(INST_TYPE [`:idx`,`:X`; `:idx`,`:I`]
                   RH_GRADED_DEG_ADD_MONOIDAL)) THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_GRADED_DEGS_ADD_CLOSED) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(g:(idx->num)#(idx->num)->(idx->num)#(idx->num)) rh_graded_deg_zero =
                rh_graded_deg_zero`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`rh_graded_deg_zero:(idx->num)#(idx->num)`;
      `rh_graded_deg_zero:(idx->num)#(idx->num)`] o
     check (fun th -> can (find_term ((=) `g:(idx->num)#(idx->num)->(idx->num)#(idx->num)`)) (concl th) &&
                      can (find_term ((=) `rh_graded_deg_add:(idx->num)#(idx->num)->(idx->num)#(idx->num)->(idx->num)#(idx->num)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `rh_graded_deg_add rh_graded_deg_zero rh_graded_deg_zero =
      (rh_graded_deg_zero:(idx->num)#(idx->num))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[rh_graded_deg_add; rh_graded_prod_op; rh_graded_fun_op;
                  rh_graded_deg_zero; ADD_CLAUSES];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM PAIR] THEN
    SIMP_TAC[rh_graded_deg_add; rh_graded_prod_op; rh_graded_fun_op; rh_graded_deg_zero; PAIR_EQ;
      FUN_EQ_THM; ARITH_RULE `x:num = x + x <=> x = 0`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:num->bool`,`s:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[ITERATE_CLAUSES; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[rh_graded_deg_zero]);;

let RH_GRADED_WORD_CONGR_IN = prove
 (`!(Xs:idx->bool) (Is:idx->bool) (Ys:idx->bool) (Js:idx->bool) g n d w.
        (!d. d IN rh_graded_degs Xs Is ==> g d IN rh_graded_degs Ys Js) /\
        (!d e. d IN rh_graded_degs Xs Is /\ e IN rh_graded_degs Xs Is
               ==> g (rh_graded_deg_add d e) = rh_graded_deg_add (g d) (g e)) /\
        d IN rh_graded_degs Xs Is /\
        w IN rh_graded_word rh_graded_deg_add n d
        ==> (\i. g (w i)) IN rh_graded_word rh_graded_deg_add n (g d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(CONJUNCT2(INST_TYPE [`:idx`,`:X`; `:idx`,`:I`]
                   RH_GRADED_DEG_ADD_MONOIDAL)) THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_GRADED_ADD_HOM_ITERATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`{i:num | i < n}`; `w:num->(idx->num)#(idx->num)`]) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; RH_GRADED_WORD_LETTER_LEMMA] THEN STRIP_TAC THEN
  UNDISCH_TAC `w IN rh_graded_word rh_graded_deg_add n
                 (d:(idx->num)#(idx->num))` THEN
  REWRITE_TAC[rh_graded_word; IN_ELIM_THM] THEN ASM_SMT_TAC[rh_graded_deg_zero]);;

let RH_GRADED_WORD_CONGR = prove
 (`!(Xs:idx->bool) (Is:idx->bool) (Ys:idx->bool) (Js:idx->bool) g n d.
        FINITE Xs /\ FINITE Is /\ FINITE Ys /\ FINITE Js /\
        BIJ g (rh_graded_degs Xs Is) (rh_graded_degs Ys Js) /\
        (!d e. d IN rh_graded_degs Xs Is /\ e IN rh_graded_degs Xs Is
               ==> g (rh_graded_deg_add d e) = rh_graded_deg_add (g d) (g e)) /\
        d IN rh_graded_degs Xs Is
        ==> BIJ (rh_graded_word_congr g) (rh_graded_word rh_graded_deg_add n d)
                (rh_graded_word rh_graded_deg_add n (g d))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(CONJUNCT2(INST_TYPE [`:idx`,`:X`; `:idx`,`:I`]
                   RH_GRADED_DEG_ADD_MONOIDAL)) THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_GRADED_ADD_HOM_ITERATE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[BIJ; INJ]; STRIP_TAC] THEN
  SUBGOAL_THEN `neutral rh_graded_deg_add =
                (rh_graded_deg_zero:(idx->num)#(idx->num))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[rh_graded_deg_zero]; ALL_TAC] THEN
  REWRITE_TAC[BIJ; INJ; SURJ; rh_graded_word_congr] THEN
  SUBGOAL_THEN
   `!w. w IN rh_graded_word rh_graded_deg_add n d
        ==> (\i. g (w i)) IN rh_graded_word rh_graded_deg_add n
                 ((g:(idx->num)#(idx->num)->(idx->num)#(idx->num)) d)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_WORD_CONGR_IN; BIJ; INJ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_WORD_EXT; BIJ; INJ; RH_GRADED_WORD_LETTER_LEMMA];
    ALL_TAC] THEN
  X_GEN_TAC `w':num->(idx->num)#(idx->num)` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?h. !y. y IN rh_graded_degs Ys Js
            ==> h y IN rh_graded_degs Xs Is /\
                (g:(idx->num)#(idx->num)->(idx->num)#(idx->num)) (h y) = y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[BIJ; SURJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. (w':num->(idx->num)#(idx->num)) i IN rh_graded_degs Ys Js`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_WORD_LETTER_LEMMA; BIJ; INJ];
    ALL_TAC] THEN
  EXISTS_TAC `\i. if i < n then (h:(idx->num)#(idx->num)->(idx->num)#(idx->num))
                                  ((w':num->(idx->num)#(idx->num)) i)
                  else rh_graded_deg_zero` THEN
  SUBGOAL_THEN
   `!i. (\i. if i < n then (h:(idx->num)#(idx->num)->(idx->num)#(idx->num))
                             ((w':num->(idx->num)#(idx->num)) i)
             else rh_graded_deg_zero) i IN rh_graded_degs Xs Is`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_DEGS_ADD_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\i. (g:(idx->num)#(idx->num)->(idx->num)#(idx->num))
           ((\i. if i < n then h ((w':num->(idx->num)#(idx->num)) i)
                 else rh_graded_deg_zero) i)) = w'`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `w' IN rh_graded_word rh_graded_deg_add n
                   ((g:(idx->num)#(idx->num)->(idx->num)#(idx->num)) d)` THEN
    ASM_REWRITE_TAC[rh_graded_word; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_graded_word; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[GSYM NOT_LT; rh_graded_deg_zero]; ALL_TAC] THEN
  UNDISCH_TAC `BIJ (g:(idx->num)#(idx->num)->(idx->num)#(idx->num))
                 (rh_graded_degs Xs Is) (rh_graded_degs Ys Js)` THEN
  REWRITE_TAC[BIJ; INJ] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN
  UNDISCH_TAC `w' IN rh_graded_word rh_graded_deg_add n
                 ((g:(idx->num)#(idx->num)->(idx->num)#(idx->num)) d)` THEN
  REWRITE_TAC[rh_graded_word; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let RH_GRADED_PRESSURE_EQ_OF_COST_EQ = prove
 (`!(k:A ring) v P a b g.
        rh_plane_price k v P /\ rh_graded k a /\ rh_graded k b /\
        BIJ g (rh_graded_degrees a) (rh_graded_degrees b) /\
        (!n d. d IN rh_graded_degrees a
               ==> rh_graded_cost k a P n d = rh_graded_cost k b P n (g d)) /\
        (!d. d IN rh_graded_degrees a
             ==> rh_graded_score a d = rh_graded_score b (g d))
        ==> rh_graded_pressure k a P = rh_graded_pressure k b P`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_graded_pressure] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[BIJ; SURJ; RH_GRADED_COST_EQ_BOT; rh_graded_rate]);;

let RH_GRADED_PRES_SECTOR_VIEW_REL = prove
 (`!(a:(A)rh_graded) n d s z z'.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a /\
        z IN rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a) n d /\
        z' IN rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a) n d
        ==> (rh_view_rel (rh_graded_sector_view a n d) s z z' <=>
             (!i. i < n
                  ==> rh_view_rel (rh_view_center (rh_graded_label a)) s
                        (ixapp {j | j < n} (ixfst z) i)
                        (ixapp {j | j < n} (ixfst z') i)) /\
             (!i. i < n
                  ==> rh_graded_deg_rel a s
                        (rh_graded_decode a (ixapp {j | j < n} (ixsnd z) i))
                        (rh_graded_decode a (ixapp {j | j < n} (ixsnd z') i))))`,
  ASM_SMT_TAC[RH_GRADED_PRES_INDICES_LETTER; RH_GRADED_WORD_CODES_SUBSET; rh_graded_word_codes;
    FUN_IN_IMAGE; rh_graded_sector_view; RH_VIEW_REL_PROD_PAIR; RH_VIEW_REL_POW; RH_VIEW_REL_COMAP;
    RH_VIEW_REL_CENTER; rh_graded_l; RH_GRADED_DEGREE_VIEW_REL]);;

let RH_GRADED_PRES_INDICES_EXT = prove
 (`!(a:(A)rh_graded) n d u u'.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a /\
        u IN rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a) n d /\
        u' IN rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a) n d /\
        (!i. i < n ==> ixapp {j | j < n} (ixfst u) i = ixapp {j | j < n} (ixfst u') i) /\
        (!i. i < n
             ==> rh_graded_decode a (ixapp {j | j < n} (ixsnd u) i) =
                 rh_graded_decode a (ixapp {j | j < n} (ixsnd u') i))
        ==> u = u'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:(A)rh_graded`; `n:num`; `d:(idx->num)#(idx->num)`; `u:idx`]
         RH_GRADED_PRES_INDICES_LETTER) THEN
  MP_TAC(SPECL [`a:(A)rh_graded`; `n:num`; `d:(idx->num)#(idx->num)`; `u':idx`]
         RH_GRADED_PRES_INDICES_LETTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->(idx->num)#(idx->num)) i = w' i` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ixfst u = ixfst u' /\ ixsnd u = ixsnd u'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXPI_EXT; FINITE_NUMSEG_LT; ixpow];
      ASM_SIMP_TAC[rh_graded_word_code; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM]];
    ASM_SMT_TAC[]]);;

(* The map of sector indices along a bijection f of labels and an additive  *)
(* bijection g of degrees, letter by letter.                                *)

let RH_GRADED_PRES_REINDEX_MAP = prove
 (`!(k:A ring) a b f g n d.
        rh_graded k a /\ rh_graded k b /\
        BIJ f (rh_graded_l a) (rh_graded_l b) /\
        BIJ g (rh_graded_degrees a) (rh_graded_degrees b) /\
        (!d e. d IN rh_graded_degrees a /\ e IN rh_graded_degrees a
               ==> g (rh_graded_deg_add d e) = rh_graded_deg_add (g d) (g e)) /\
        d IN rh_graded_degrees a
        ==> ?e. BIJ e
                  (rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a) n d)
                  (rh_graded_indices (rh_graded_l b) (rh_graded_x b) (rh_graded_i b) n
                                     (g d)) /\
                !z. z IN rh_graded_indices (rh_graded_l a) (rh_graded_x a)
                                           (rh_graded_i a) n d
                    ==> e z IN
                          rh_graded_indices (rh_graded_l b) (rh_graded_x b)
                                            (rh_graded_i b) n (g d) /\
                        (!i. i < n
                             ==> ixapp {j | j < n} (ixfst (e z)) i =
                                 f (ixapp {j | j < n} (ixfst z) i) /\
                                 rh_graded_decode b (ixapp {j | j < n} (ixsnd (e z)) i) =
                                 g (rh_graded_decode a (ixapp {j | j < n} (ixsnd z) i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  SUBGOAL_THEN
   `(!l. l IN rh_graded_l (a:(A)rh_graded) ==> (f:idx->idx) l IN rh_graded_l (b:(A)rh_graded)) /\
    (?finv. !l'. l' IN rh_graded_l b ==> finv l' IN rh_graded_l a /\ f (finv l') = l')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; SURJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!d. d IN rh_graded_degrees (a:(A)rh_graded)
         ==> (g:(idx->num)#(idx->num)->(idx->num)#(idx->num)) d IN
             rh_graded_degrees (b:(A)rh_graded))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:(idx->num)#(idx->num)->(idx->num)#(idx->num)) d IN
                rh_graded_degrees (b:(A)rh_graded)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `e = \z. ixpair (ixfun {i:num | i < n}
                     (\i. (f:idx->idx) (ixapp {j:num | j < n} (ixfst z) i)))
                   (ixfun {i:num | i < n}
                     (\i. rh_graded_code (b:(A)rh_graded)
                            ((g:(idx->num)#(idx->num)->(idx->num)#(idx->num))
                               (rh_graded_decode (a:(A)rh_graded)
                                  (ixapp {j:num | j < n} (ixsnd z) i)))))` THEN
  SUBGOAL_THEN
   `!z. z IN rh_graded_indices (rh_graded_l (a:(A)rh_graded)) (rh_graded_x a)
                               (rh_graded_i a) n d
        ==> (e:idx->idx) z IN
              rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b)
                                (rh_graded_i b) n
                                ((g:(idx->num)#(idx->num)->(idx->num)#(idx->num)) d) /\
            (!i. i < n
                 ==> ixapp {j:num | j < n} (ixfst (e z)) i =
                     (f:idx->idx) (ixapp {j:num | j < n} (ixfst z) i) /\
                     rh_graded_decode b (ixapp {j:num | j < n} (ixsnd (e z)) i) =
                     g (rh_graded_decode a (ixapp {j:num | j < n} (ixsnd z) i)))`
  (LABEL_TAC "e") THENL
   [X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:(A)rh_graded`; `n:num`; `d:(idx->num)#(idx->num)`; `z:idx`]
           RH_GRADED_PRES_INDICES_LETTER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))))) THEN
    EXPAND_TAC "e" THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM;
      RH_GRADED_PRES_DECODE_CODE; rh_graded_indices; TR_BASIC_IXPAIR_IN_IXPROD] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM];
      REWRITE_TAC[rh_graded_word_codes; IN_IMAGE] THEN
      EXISTS_TAC `\i. (g:(idx->num)#(idx->num)->(idx->num)#(idx->num))
                        ((w:num->(idx->num)#(idx->num)) i)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[rh_graded_word_code; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM;
          rh_graded_code];
        ASM_SMT_TAC[RH_GRADED_WORD_CONGR_IN; rh_graded_degrees]]];
    ALL_TAC] THEN
  EXISTS_TAC `e:idx->idx` THEN CONJ_TAC THENL [ALL_TAC; USE_THEN "e" ACCEPT_TAC] THEN
  ASM_SIMP_TAC[BIJ; INJ; SURJ] THEN
  CONJ_TAC THENL
   [(MAP_EVERY X_GEN_TAC [`z1:idx`; `z2:idx`] THEN STRIP_TAC THEN
      MATCH_MP_TAC RH_GRADED_PRES_INDICES_EXT THEN
      MAP_EVERY EXISTS_TAC [`a:(A)rh_graded`; `n:num`; `d:(idx->num)#(idx->num)`] THEN
      ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:(A)rh_graded`; `n:num`; `d:(idx->num)#(idx->num)`; `z1:idx`]
             RH_GRADED_PRES_INDICES_LETTER) THEN
      MP_TAC(SPECL [`a:(A)rh_graded`; `n:num`; `d:(idx->num)#(idx->num)`; `z2:idx`]
             RH_GRADED_PRES_INDICES_LETTER) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w2:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `w1:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
      MAP_EVERY (fun z -> USE_THEN "e" (MP_TAC o SPEC z) THEN
                          ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
        [`z1:idx`; `z2:idx`] THEN
  CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SMT_TAC[BIJ; INJ]);
    (X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:(A)rh_graded`; `n:num`;
                `(g:(idx->num)#(idx->num)->(idx->num)#(idx->num)) d`; `y:idx`]
         RH_GRADED_PRES_INDICES_LETTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`rh_graded_x (a:(A)rh_graded)`; `rh_graded_i (a:(A)rh_graded)`;
                `rh_graded_x (b:(A)rh_graded)`; `rh_graded_i (b:(A)rh_graded)`;
                `g:(idx->num)#(idx->num)->(idx->num)#(idx->num)`; `n:num`;
                `d:(idx->num)#(idx->num)`] RH_GRADED_WORD_CONGR) THEN
  ASM_REWRITE_TAC[GSYM rh_graded_degrees] THEN
  REWRITE_TAC[BIJ; SURJ] THEN
  DISCH_THEN(MP_TAC o SPEC `w':num->(idx->num)#(idx->num)` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[rh_graded_word_congr] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `z = ixpair (ixfun {i:num | i < n}
                  (\i. (finv:idx->idx) (ixapp {j:num | j < n} (ixfst y) i)))
               (rh_graded_word_code (rh_graded_x (a:(A)rh_graded)) (rh_graded_i a) n w)` THEN
  SUBGOAL_THEN
   `z IN rh_graded_indices (rh_graded_l (a:(A)rh_graded)) (rh_graded_x a)
                           (rh_graded_i a) n d`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    REWRITE_TAC[rh_graded_indices; TR_BASIC_IXPAIR_IN_IXPROD] THEN ASM_SIMP_TAC[ixpow;
      TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM; rh_graded_word_codes; FUN_IN_IMAGE];
    ALL_TAC] THEN
  EXISTS_TAC `z:idx` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RH_GRADED_PRES_INDICES_EXT THEN
  MAP_EVERY EXISTS_TAC [`b:(A)rh_graded`; `n:num`;
                        `(g:(idx->num)#(idx->num)->(idx->num)#(idx->num)) d`] THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "e" (MP_TAC o SPEC `z:idx`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ixfst z = ixfun {i:num | i < n}
                (\i. (finv:idx->idx) (ixapp {j:num | j < n} (ixfst y) i)) /\
    ixsnd z = rh_graded_word_code (rh_graded_x (a:(A)rh_graded)) (rh_graded_i a) n w`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[TR_BASIC_IXPAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (w:num->(idx->num)#(idx->num)) i IN rh_graded_degrees (a:(A)rh_graded)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_degrees; RH_GRADED_WORD_LETTER_LEMMA];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_graded_word_code; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM;
    GSYM rh_graded_code; RH_GRADED_PRES_DECODE_CODE] THEN
  UNDISCH_TAC `(\i. (g:(idx->num)#(idx->num)->(idx->num)#(idx->num))
                    ((w:num->(idx->num)#(idx->num)) i)) = w'` THEN
  SIMP_TAC[FUN_EQ_THM])]);;

let RH_GRADED_PRESSURE_REINDEX = prove
 (`!(k:A ring) v P a b f g.
        rh_plane_price k v P /\ rh_graded k a /\ rh_graded k b /\
        BIJ f (rh_graded_l a) (rh_graded_l b) /\
        BIJ g (rh_graded_degrees a) (rh_graded_degrees b) /\
        (!d e. d IN rh_graded_degrees a /\ e IN rh_graded_degrees a
               ==> g (rh_graded_deg_add d e) = rh_graded_deg_add (g d) (g e)) /\
        rh_view_center (rh_graded_label a) =
        rh_view_comap (rh_graded_l a) (rh_view_center (rh_graded_label b)) f /\
        (!s d e. d IN rh_graded_degrees a /\ e IN rh_graded_degrees a
                 ==> (rh_graded_deg_rel a s d e <=>
                      rh_graded_deg_rel b s (g d) (g e))) /\
        (!l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a
               ==> rh_graded_coeff a l d = rh_graded_coeff b (f l) (g d)) /\
        (!d. d IN rh_graded_degrees a
             ==> rh_graded_score a d = rh_graded_score b (g d))
        ==> rh_graded_pressure k a P = rh_graded_pressure k b P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_plane_price; rh_price]; ALL_TAC] THEN
  MATCH_MP_TAC RH_GRADED_PRESSURE_EQ_OF_COST_EQ THEN
  MAP_EVERY EXISTS_TAC [`v:A->real`; `g:(idx->num)#(idx->num)->(idx->num)#(idx->num)`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:(idx->num)#(idx->num)->(idx->num)#(idx->num)) d IN
                rh_graded_degrees (b:(A)rh_graded)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  REWRITE_TAC[rh_graded_cost] THEN
  MP_TAC(SPEC_ALL RH_GRADED_PRES_REINDEX_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->idx` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e"))) THEN
  MATCH_MP_TAC RH_PRICE_COST_EQUIV THEN
  MAP_EVERY EXISTS_TAC [`v:A->real`; `e:idx->idx`] THEN
  ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_FINITE; RH_GRADED_SECTOR_VIEW_CARRIER; rh_graded_sector;
    RING_PRODUCT] THEN
  REPEAT CONJ_TAC THENL
  [(REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `x IN rh_graded_indices (rh_graded_l (a:(A)rh_graded)) (rh_graded_x a)
                           (rh_graded_i a) n d /\
    y IN rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a) n d`
  THENL
   [ASM_SMT_TAC[RH_GRADED_PRES_SECTOR_VIEW_REL; RH_GRADED_PRES_INDICES_LETTER; RH_VIEW_REL_COMAP];
    ASM_SMT_TAC[RH_GRADED_SECTOR_VIEW_CARRIER; RH_VIEW_REL_IN]]);
   (X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  USE_THEN "e" (MP_TAC o SPEC `x:idx`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`a:(A)rh_graded`; `n:num`; `d:(idx->num)#(idx->num)`; `x:idx`]
         RH_GRADED_PRES_INDICES_LETTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `wx:num->(idx->num)#(idx->num)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))))) THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[])]);;

let RH_GRADED_PRESSURE_LABEL = prove
 (`!(k:A ring) v P a B.
        rh_plane_price k v P /\ rh_graded k a /\
        rh_view_carrier B = rh_graded_l a /\
        rh_view_le (rh_view_center B) (rh_view_center (rh_graded_label a))
        ==> lib_ereal_le
              (rh_graded_pressure k
                 (RhGraded B (rh_graded_x a) (rh_graded_row a) (rh_graded_i a)
                    (rh_graded_tap a) (rh_graded_score a) (rh_graded_coeff a)) P)
              (rh_graded_pressure k a P)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `b = RhGraded B (rh_graded_x a) (rh_graded_row a) (rh_graded_i a)
                    (rh_graded_tap (a:(A)rh_graded)) (rh_graded_score a)
                    (rh_graded_coeff a)` THEN
  SUBGOAL_THEN
   `rh_graded_label (b:(A)rh_graded) = B /\ rh_graded_x b = rh_graded_x a /\
    rh_graded_row b = rh_graded_row a /\ rh_graded_i b = rh_graded_i a /\
    rh_graded_tap b = rh_graded_tap a /\ rh_graded_score b = rh_graded_score a /\
    rh_graded_coeff b = rh_graded_coeff a`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_label; rh_graded_x; rh_graded_row; rh_graded_i; rh_graded_tap;
     rh_graded_score; rh_graded_coeff];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_graded (k:A ring) b` ASSUME_TAC THENL
   [UNDISCH_TAC `rh_graded (k:A ring) a` THEN
    ASM_SIMP_TAC[rh_graded; rh_graded_l];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_GRADED_PRESSURE_LE_OF_COST_LE THEN
  MAP_EVERY EXISTS_TAC [`v:A->real`; `v:A->real`] THEN
  ASM_SIMP_TAC[rh_graded_degrees] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_graded_cost; rh_graded_sector; rh_graded_decode] THEN
  MATCH_MP_TAC RH_PRICE_COST_MONO THEN EXISTS_TAC `v:A->real` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_plane_price; rh_price];
    ASM_SMT_TAC[RH_GRADED_SECTOR_VIEW_FINITE; rh_graded_degrees; rh_graded];
    ASM_SMT_TAC[rh_graded_sector_view; RH_VIEW_REL_PROD; RH_VIEW_REL_POW; RH_VIEW_REL_CENTER;
      rh_graded_l; rh_graded_degree_view];
    ASM_SMT_TAC[rh_view_le; rh_graded_sector_view; RH_VIEW_REL_PROD; RH_VIEW_REL_POW;
      RH_VIEW_REL_CENTER; rh_graded_l; rh_graded_degree_view];
    REWRITE_TAC[RING_PRODUCT]]);;

let RH_GRADED_SECTOR_LETTERS = prove
 (`!(a:(A)rh_graded) n d z.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a /\
        z IN rh_view_carrier (rh_graded_sector_view a n d)
        ==> ?wd. wd IN rh_graded_word rh_graded_deg_add n d /\
                 !i. i < n
                     ==> rh_graded_decode a (ixapp {j | j < n} (ixsnd z) i) =
                         wd i`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `z IN rh_view_carrier (rh_graded_sector_view (a:(A)rh_graded) n d)` THEN
  ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_CARRIER; rh_graded_indices] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  REWRITE_TAC[rh_graded_word_codes; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `wd:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  ASM_SMT_TAC[rh_graded_word_code; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; rh_graded_decode;
    RH_GRADED_DEG_CODE; RH_GRADED_WORD_LETTER_LEMMA; rh_graded_degrees]);;

let RH_GRADED_W_WORD = prove
 (`!(Xs:idx->bool) (Is:idx->bool) (w:(idx->num)#(idx->num)->real) n d wd.
        (!d e. d IN rh_graded_degs Xs Is /\ e IN rh_graded_degs Xs Is
               ==> w (rh_graded_deg_add d e) = w d + w e) /\
        d IN rh_graded_degs Xs Is /\
        wd IN rh_graded_word rh_graded_deg_add n d
        ==> w d = sum {i | i < n} (\i. w (wd i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(CONJUNCT2(INST_TYPE [`:idx`,`:X`; `:idx`,`:I`]
                   RH_GRADED_DEG_ADD_MONOIDAL)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rh_graded_deg_zero IN rh_graded_degs (Xs:idx->bool) (Is:idx->bool) /\
                (!d e. d IN rh_graded_degs Xs Is /\ e IN rh_graded_degs Xs Is
                       ==> rh_graded_deg_add d e IN rh_graded_degs Xs Is)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_graded_degs; IN_ELIM_THM; rh_graded_deg_zero; rh_graded_deg_add;
      rh_graded_prod_op; rh_graded_fun_op; ADD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:(idx->num)#(idx->num)->real) rh_graded_deg_zero = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_deg_add; rh_graded_prod_op; rh_graded_fun_op; rh_graded_deg_zero];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. FINITE s
        ==> (!i. i IN s ==> (wd:num->(idx->num)#(idx->num)) i IN
                            rh_graded_degs Xs Is)
            ==> iterate rh_graded_deg_add s wd IN rh_graded_degs Xs Is /\
                w (iterate rh_graded_deg_add s wd) = sum s (\i. w (wd i))`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_SIMP_TAC[ITERATE_CLAUSES; SUM_CLAUSES; FORALL_IN_INSERT; GSYM rh_graded_deg_zero];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `{i:num | i < n}`) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_GRADED_WORD_LETTER_LEMMA];
    ALL_TAC] THEN
  UNDISCH_TAC `wd IN rh_graded_word rh_graded_deg_add n
                 (d:(idx->num)#(idx->num))` THEN
  SIMP_TAC[rh_graded_word; IN_ELIM_THM]);;

let RH_GRADED_FACE_SECTOR = prove
 (`!(k:A ring) a w n d z.
        rh_graded k a /\
        (!d e. d IN rh_graded_degrees a /\ e IN rh_graded_degrees a
               ==> w (rh_graded_deg_add d e) = w d + w e) /\
        (!l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a /\
               ~(rh_graded_coeff a l d = ring_0 k) ==> &0 <= w d) /\
        d IN rh_graded_degrees a /\
        z IN rh_view_carrier (rh_graded_sector_view a n d)
        ==> rh_graded_sector k
              (RhGraded (rh_graded_label a) (rh_graded_x a) (rh_graded_row a)
                 (rh_graded_i a) (rh_graded_tap a) (rh_graded_score a)
                 (\l d. if w d = &0 then rh_graded_coeff a l d else ring_0 k))
              n d z =
            if w d = &0 then rh_graded_sector k a n d z else ring_0 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE (rh_graded_x (a:(A)rh_graded)) /\ FINITE (rh_graded_i a) /\
    (!l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a
           ==> rh_graded_coeff a l d IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded; rh_graded_degrees]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_GRADED_SECTOR_LETTERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `wd:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. i < n ==> ixapp {j | j < n} (ixfst z) i IN rh_graded_l (a:(A)rh_graded) /\
                  (wd:num->(idx->num)#(idx->num)) i IN rh_graded_degrees a`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_SECTOR_INDEX; rh_graded_degrees; RH_GRADED_WORD_LETTER_LEMMA];
    ALL_TAC] THEN
  REWRITE_TAC[rh_graded_sector; rh_graded_coeff; rh_graded_decode; rh_graded_x;
              rh_graded_i] THEN
  REWRITE_TAC[GSYM rh_graded_decode] THEN
  SUBGOAL_THEN
   `!f. ring_product (k:A ring) {i | i < n}
          (\i. f (ixapp {j | j < n} (ixfst z) i)
                 (rh_graded_decode (a:(A)rh_graded)
                    (ixapp {j | j < n} (ixsnd z) i))) =
        ring_product k {i | i < n}
          (\i. f (ixapp {j | j < n} (ixfst z) i)
                 ((wd:num->(idx->num)#(idx->num)) i))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?i. i < n /\
        rh_graded_coeff (a:(A)rh_graded) (ixapp {j | j < n} (ixfst z) i)
          ((wd:num->(idx->num)#(idx->num)) i) = ring_0 k`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[RING_PRODUCT_ZERO; FINITE_NUMSEG_LT; IN_ELIM_THM; COND_ID] THEN
    MATCH_MP_TAC RING_PRODUCT_ZERO THEN
    EXISTS_TAC `i0:num` THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COND_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> &0 <= w ((wd:num->(idx->num)#(idx->num)) i)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `w ((wd:num->(idx->num)#(idx->num)) i) = &0`
    (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`\i. w ((wd:num->(idx->num)#(idx->num)) i):real`;
                   `{i:num | i < n}`] SUM_POS_EQ_0) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_GRADED_W_WORD; rh_graded_degrees];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j. j < n /\ ~(w ((wd:num->(idx->num)#(idx->num)) j) = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_EQ_0; RH_GRADED_W_WORD; rh_graded_degrees];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `j:num` THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let RH_GRADED_PRESSURE_FACE = prove
 (`!(k:A ring) v P a w.
        rh_plane_price k v P /\ rh_graded k a /\
        (!d e. d IN rh_graded_degrees a /\ e IN rh_graded_degrees a
               ==> w (rh_graded_deg_add d e) = w d + w e) /\
        (!l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a /\
               ~(rh_graded_coeff a l d = ring_0 k) ==> &0 <= w d)
        ==> lib_ereal_le
              (rh_graded_pressure k
                 (RhGraded (rh_graded_label a) (rh_graded_x a) (rh_graded_row a)
                    (rh_graded_i a) (rh_graded_tap a) (rh_graded_score a)
                    (\l d. if w d = &0 then rh_graded_coeff a l d
                           else ring_0 k)) P)
              (rh_graded_pressure k a P)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `b = RhGraded (rh_graded_label a) (rh_graded_x a) (rh_graded_row a)
          (rh_graded_i a) (rh_graded_tap a) (rh_graded_score a)
          (\l d. if w d = &0 then rh_graded_coeff (a:(A)rh_graded) l d
                 else ring_0 k)` THEN
  SUBGOAL_THEN
   `rh_graded_label (b:(A)rh_graded) = rh_graded_label a /\
    rh_graded_x b = rh_graded_x a /\ rh_graded_row b = rh_graded_row a /\
    rh_graded_i b = rh_graded_i a /\ rh_graded_tap b = rh_graded_tap a /\
    rh_graded_score b = rh_graded_score a /\
    rh_graded_coeff b = (\l d. if w d = &0 then rh_graded_coeff a l d
                               else ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_label; rh_graded_x; rh_graded_row; rh_graded_i; rh_graded_tap;
     rh_graded_score; rh_graded_coeff];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_graded (k:A ring) b` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded; rh_graded_l; RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_GRADED_PRESSURE_LE_OF_COST_LE THEN
  MAP_EVERY EXISTS_TAC [`v:A->real`; `v:A->real`] THEN
  ASM_REWRITE_TAC[rh_graded_degrees] THEN
  X_GEN_TAC `n:num` THEN X_GEN_TAC `d:(idx->num)#(idx->num)` THEN STRIP_TAC THEN
  REWRITE_TAC[rh_graded_cost] THEN
  SUBGOAL_THEN `rh_graded_sector_view (b:(A)rh_graded) n d =
                rh_graded_sector_view (a:(A)rh_graded) n d`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[rh_graded_sector_view; rh_graded_degree_view]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN rh_view_carrier (rh_graded_sector_view (a:(A)rh_graded) n d)
        ==> rh_graded_sector (k:A ring) b n d z =
            if w d = &0 then rh_graded_sector k a n d z else ring_0 k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_FACE_SECTOR; rh_graded_degrees];
    ALL_TAC] THEN
  ASM_CASES_TAC `w (d:(idx->num)#(idx->num)) = &0` THENL
   [ASM_SMT_TAC[RH_BOT_LE_REFL; RH_PRICE_VIEW_API_COST_CONGR];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[RH_GRADED_BOT_LE_SOME] `x = NONE ==> rh_bot_le x y`) THEN
  ASM_SMT_TAC[RH_PRICE_VIEW_API_COST_CONGR; RH_PRICE_COST_ZERO; rh_plane_price; rh_price]);;

let RH_GRADED_DEGS_EMPTY = prove
 (`rh_graded_degs ({}:idx->bool) ({}:idx->bool) = {rh_graded_deg_zero}`,
  REWRITE_TAC[EXTENSION; IN_SING; rh_graded_degs; IN_ELIM_THM; NOT_IN_EMPTY;
              rh_graded_deg_zero] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FUN_EQ_THM] THEN MESON_TAC[]);;

let RH_GRADED_PRES_WORD_ZERO_DEG = prove
 (`!n. rh_graded_word rh_graded_deg_add n
         (rh_graded_deg_zero:(idx->num)#(idx->num)) =
       {\i. rh_graded_deg_zero}`,
  GEN_TAC THEN
  MP_TAC(CONJUNCT2(INST_TYPE [`:idx`,`:X`; `:idx`,`:I`]
                   RH_GRADED_DEG_ADD_MONOIDAL)) THEN
  STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `w:num->(idx->num)#(idx->num)` THEN
  EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `(i:num) < n` THENL
     [MP_TAC(ISPECL [`rh_graded_deg_add:(idx->num)#(idx->num)->(idx->num)#(idx->num)->(idx->num)#(idx->num)`;
                     `n:num`; `rh_graded_deg_zero:(idx->num)#(idx->num)`;
                     `w:num->(idx->num)#(idx->num)`; `i:num`] RH_GRADED_WORD_LE) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `c:(idx->num)#(idx->num)` THEN
      REWRITE_TAC[rh_graded_deg_add; rh_graded_prod_op; rh_graded_fun_op;
                  rh_graded_deg_zero; PAIR_EQ; FUN_EQ_THM] THEN
      ONCE_REWRITE_TAC[GSYM PAIR] THEN ASM_SIMP_TAC[PAIR_EQ; FUN_EQ_THM; ADD_EQ_0];
      UNDISCH_TAC `w IN rh_graded_word rh_graded_deg_add n
                     (rh_graded_deg_zero:(idx->num)#(idx->num))` THEN
      ASM_REWRITE_TAC[rh_graded_word; IN_ELIM_THM; rh_graded_deg_zero] THEN ASM_MESON_TAC[NOT_LT]];
    ASM_SIMP_TAC[rh_graded_word; IN_ELIM_THM; rh_graded_deg_zero; ITERATE_EQ_NEUTRAL]]);;

let RH_GRADED_COST_FINITE = prove
 (`!(k:A ring) v P a n d.
        rh_plane_price k v P /\ rh_graded k a /\
        rh_graded_x a = {} /\ rh_graded_i a = {} /\ d IN rh_graded_degrees a
        ==> rh_graded_cost k a P n d =
            rh_bot_sum {i | i < n}
              (\i. rh_price_cost k P (rh_view_center (rh_graded_label a))
                     (\l. rh_graded_coeff a l rh_graded_deg_zero))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `d:(idx->num)#(idx->num) = rh_graded_deg_zero` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `d IN rh_graded_degrees (a:(A)rh_graded)` THEN
    ASM_REWRITE_TAC[rh_graded_degrees; RH_GRADED_DEGS_EMPTY; IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_plane_price; rh_price]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_graded_l (a:(A)rh_graded))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN rh_graded_l a
        ==> rh_graded_coeff (a:(A)rh_graded) l rh_graded_deg_zero IN
            ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded; RH_GRADED_DEGS_EMPTY];
    ALL_TAC] THEN
  ABBREV_TAC `c0 = rh_graded_word_code {} {} n
                     (\i:num. rh_graded_deg_zero:(idx->num)#(idx->num))` THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_graded_sector_view (a:(A)rh_graded) n rh_graded_deg_zero) =
    ixprod (ixpow (rh_graded_l a) n) {c0}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_SECTOR_VIEW_CARRIER; FINITE_EMPTY; rh_graded_indices;
     rh_graded_word_codes;
     RH_GRADED_PRES_WORD_ZERO_DEG; IMAGE_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_PRICE_COST_TPOW; RH_VIEW_REL_CENTER; GSYM rh_graded_l; rh_graded_cost] THEN
  MATCH_MP_TAC RH_PRICE_COST_EQUIV THEN
  MAP_EVERY EXISTS_TAC [`v:A->real`; `ixfst`] THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_POW; RH_VIEW_REL_CENTER; GSYM rh_graded_l] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXPOW; FINITE_SING];
    REWRITE_TAC[BIJ; INJ; SURJ; TR_BASIC_IN_IXPROD; IN_SING] THEN
    SMT_TAC[TR_BASIC_IXPAIR];
    ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR;
      rh_graded_sector_view; RH_VIEW_REL_PROD; RH_VIEW_REFL];
    REWRITE_TAC[rh_graded_sector; RING_PRODUCT];
    ASM_SIMP_TAC[tr_tensor_tpow; tr_tensor_tpi; rh_graded_sector; rh_graded_decode;
      rh_graded_deg_decode; NOT_IN_EMPTY; rh_graded_deg_zero]]);;

let RH_GRADED_PRESSURE_FINITE = prove
 (`!(k:A ring) v P a.
        rh_plane_price k v P /\ rh_graded k a /\
        rh_graded_x a = {} /\ rh_graded_i a = {} /\
        (?l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a /\
               ~(rh_graded_coeff a l d = ring_0 k))
        ==> rh_graded_pressure k a P =
            lib_ereal (rh_bot_unbot (&0)
              (rh_price_cost k P (rh_view_center (rh_graded_label a))
                 (\l. rh_graded_coeff a l rh_graded_deg_zero)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `l0:idx` (X_CHOOSE_THEN `d0:(idx->num)#(idx->num)`
        STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `rh_graded_degrees (a:(A)rh_graded) = {rh_graded_deg_zero}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_graded_degrees; RH_GRADED_DEGS_EMPTY]; ALL_TAC] THEN
  UNDISCH_TAC `d0 IN rh_graded_degrees (a:(A)rh_graded)` THEN
  ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `~(rh_price_cost (k:A ring) P (rh_view_center (rh_graded_label a))
        (\l. rh_graded_coeff a l rh_graded_deg_zero) = NONE)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_COST_EQ_BOT_OF_SEPARATES; RH_GRADED_SEPARATES_CENTER; RH_VIEW_REL_CENTER;
     rh_graded_l; rh_graded; RH_GRADED_DEGS_EMPTY; rh_plane_price; rh_price];
    ALL_TAC] THEN
  ABBREV_TAC
   `C = rh_price_cost (k:A ring) P (rh_view_center (rh_graded_label a))
          (\l. rh_graded_coeff a l rh_graded_deg_zero)` THEN
  SUBGOAL_THEN `?c. (C:real option) = SOME c` (X_CHOOSE_THEN `c:real` ASSUME_TAC)
  THENL [ASM_MESON_TAC[cases "option"]; ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_bot_unbot] THEN
  SUBGOAL_THEN
   `!n. rh_graded_cost (k:A ring) a P n rh_graded_deg_zero = SOME(&n * c)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[RH_GRADED_COST_FINITE; IN_SING] THEN
    ASM_SMT_TAC[RH_BOT_SUM_SOME; SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_graded_score (a:(A)rh_graded) rh_graded_deg_zero = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded; RH_GRADED_DEGS_EMPTY; rh_graded_deg_add; rh_graded_prod_op;
     rh_graded_fun_op; rh_graded_deg_zero];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 0 < n
        ==> rh_graded_sector_nonzero (k:A ring) a n rh_graded_deg_zero /\
            rh_graded_rate k a P n rh_graded_deg_zero = c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[RH_GRADED_COST_EQ_BOT];
      ASM_REWRITE_TAC[rh_graded_rate; rh_bot_unbot; REAL_ADD_RID] THEN
      MATCH_MP_TAC(REAL_FIELD `~(n = &0) ==> (n * c) / n = c`) THEN
      REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_graded_pressure; IN_SING] THEN
  SUBGOAL_THEN
   `{lib_ereal (rh_graded_rate (k:A ring) a P n d) | n,d |
     0 < n /\ d = rh_graded_deg_zero /\ rh_graded_sector_nonzero k a n d} =
    {lib_ereal c}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `y:lib_ereal` THEN
    EQ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`1`; `rh_graded_deg_zero:(idx->num)#(idx->num)`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `{c:real}` LIB_EREAL_SUP_COE) THEN
  ASM_SIMP_TAC[FINITE_SING; NOT_INSERT_EMPTY; IMAGE_CLAUSES; SUP_SING]);;
