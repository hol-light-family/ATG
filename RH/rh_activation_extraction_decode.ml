(* ========================================================================= *)
(* Decoding through a shared label. A specialization of the sector kernel    *)
(* comparison with the degrees, the row and tap geometry and the             *)
(* coefficients unchanged: a site s decodes a new copy of g by contracting   *)
(* an auxiliary label c, with arbitrary coefficients A at the center and D   *)
(* at the copy site, so the pressure of b is at most that of a               *)
(* (RH_GRADED_PRESSURE_DECODE).                                              *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_law.ml, RH/rh_pressure_sector_defs.ml,    *)
(* Tensor/rh_price_view_pure.ml).                                            *)
(*  - Graded arrays over the field k:K ring are (K)rh_graded (valid, with    *)
(*    finite sets of labels, rows and taps: rh_graded k a); the graded law   *)
(*    is not a hypothesis: the proof cites the theorem RH_GRADED_LAW         *)
(*    (RH/rh_pressure_sector_proof.ml) at k, v and P; a plane price for v    *)
(*    is its value function P with rh_plane_price k v P; the bound           *)
(*    v x <= &1 is assumed for x in the carrier of k.                        *)
(*  - The labels of a are the codes ixpair l c of ixprod Ls Cs, Ls the       *)
(*    labels of b and Cs a FINITE set of idx; a and b have the same rows     *)
(*    and taps; their rows, taps and scores agree on the rows, the taps and  *)
(*    the degrees rh_graded_degs; the coefficient of a at ixpair l c is      *)
(*    that of b at l, on labels and degrees.                                 *)
(*  - The values of g lie in a set Qs of idx, with g:idx->idx mapping the    *)
(*    labels into Qs, as in the kernel comparison with a copy among the      *)
(*    conjuncts of rh_graded_laws (RH/rh_pressure_sector_law.ml); D is       *)
(*    D:idx->idx->K used for j IN Qs; the sum over the auxiliary labels is   *)
(*    ring_sum k Cs. The view V is V:(real^2)view with carrier Ls; its       *)
(*    pullback to the labels of a is rh_view_comap (rh_graded_l a) V ixfst,  *)
(*    the copy is rh_view_copy Ls s g, the order and sup of views are        *)
(*    rh_view_le and rh_view_sup, and that a view has D at s is              *)
(*    rh_view_has. The values of A and D are in the carrier of k. The        *)
(*    order of the pressures is lib_ereal_le.                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_law.ml";;
needs "Tensor/rh_price_view_pure.ml";;
needs "RH/rh_pressure_sector_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ACTIVATION_EXTRACTION_DECODE_DEGREE_VIEW = prove
 (`!(a:(K)rh_graded) (b:(K)rh_graded).
        FINITE (rh_graded_x b) /\ FINITE (rh_graded_i b) /\
        rh_graded_x a = rh_graded_x b /\ rh_graded_i a = rh_graded_i b /\
        (!x. x IN rh_graded_x b ==> rh_graded_row a x = rh_graded_row b x) /\
        (!j. j IN rh_graded_i b ==> rh_graded_tap a j = rh_graded_tap b j)
        ==> rh_graded_degree_view a = rh_graded_degree_view b`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_graded_degree_view] THEN BINOP_TAC THEN
  ASM_SMT_TAC[RH_VIEW_EXT; RH_GRADED_PLACE_REL]);;

let RH_GRADED_PRESSURE_DECODE = prove
 (`!(k:K ring) (v:K->real) (P:(real^2)layout->(idx->K)->real option)
    (a:(K)rh_graded) (b:(K)rh_graded) (Cs:idx->bool) (V:(real^2)view)
    (s:real^2) (Qs:idx->bool) (g:idx->idx) (A:idx->K) (D:idx->idx->K).
        rh_plane_price k v P /\
        (!x. x IN ring_carrier k ==> v x <= &1) /\
        rh_graded k a /\ rh_graded k b /\ FINITE Cs /\
        rh_graded_l a = ixprod (rh_graded_l b) Cs /\
        rh_graded_x a = rh_graded_x b /\ rh_graded_i a = rh_graded_i b /\
        (!x. x IN rh_graded_x b ==> rh_graded_row a x = rh_graded_row b x) /\
        (!j. j IN rh_graded_i b ==> rh_graded_tap a j = rh_graded_tap b j) /\
        (!d. d IN rh_graded_degs (rh_graded_x b) (rh_graded_i b)
             ==> rh_graded_score a d = rh_graded_score b d) /\
        (!l c d. l IN rh_graded_l b /\ c IN Cs /\
                 d IN rh_graded_degs (rh_graded_x b) (rh_graded_i b)
                 ==> rh_graded_coeff a (ixpair l c) d = rh_graded_coeff b l d) /\
        rh_view_carrier V = rh_graded_l b /\
        (!l. l IN rh_graded_l b ==> g l IN Qs) /\
        rh_view_le (rh_view_comap (rh_graded_l a) V ixfst) (rh_graded_label a) /\
        rh_view_le (rh_graded_label b)
                   (rh_view_sup V (rh_view_copy (rh_graded_l b) s g)) /\
        (!x. x IN rh_graded_l a ==> A x IN ring_carrier k) /\
        (!x j. x IN rh_graded_l a /\ j IN Qs ==> D x j IN ring_carrier k) /\
        rh_view_has (rh_graded_label a) s D /\
        (!l j. l IN rh_graded_l b /\ j IN Qs
               ==> ring_sum k Cs
                     (\c. ring_mul k (A (ixpair l c)) (D (ixpair l c) j)) =
                   (if g l = j then ring_1 k else ring_0 k))
        ==> lib_ereal_le (rh_graded_pressure k b P) (rh_graded_pressure k a P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_graded_x (b:(K)rh_graded)) /\ FINITE (rh_graded_i b)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_graded]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_graded_degree_view (a:(K)rh_graded) = rh_graded_degree_view (b:(K)rh_graded)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_EXTRACTION_DECODE_DEGREE_VIEW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_graded_degrees (a:(K)rh_graded) = rh_graded_degrees (b:(K)rh_graded) /\
    rh_graded_decode a = rh_graded_decode b /\
    rh_graded_code a = rh_graded_code b`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_graded_degrees; FUN_EQ_THM; rh_graded_decode; rh_graded_code];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->real`;
     `P:(real^2)layout->(idx->K)->real option`] RH_GRADED_LAW) THEN
  ASM_REWRITE_TAC[rh_graded_laws] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`a:(K)rh_graded`; `b:(K)rh_graded`; `ring_carrier (k:K ring)`; `ixfst`;
    `rh_view_center (V:(real^2)view)`; `s:real^2`; `Qs:idx->bool`; `g:idx->idx`;
    `\(x:idx) (d:(idx->num)#(idx->num)) (e:(idx->num)#(idx->num)) (j:idx).
        ring_mul (k:K ring) (if d = e then ring_1 k else ring_0 k)
          (ring_mul k ((A:idx->K) x) ((D:idx->idx->K) x j))`; `&0`] o
   CONJUNCT1 o funpow 7 CONJUNCT2) THEN
  REWRITE_TAC[LIB_EREAL_ADD_LID; SUBRING_GENERATED_RING_CARRIER] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [MESON_TAC[TR_BASIC_IXPROD_FST_SND]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[RH_VIEW_REL_CENTER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_SUP; RH_VIEW_REL_CENTER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_PURE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_VIEW_PURE_CONGR THEN
      EXISTS_TAC `\z. if ixfst (ixsnd z) = ixfst (ixsnd (ixsnd z))
                      then ring_1 (k:K ring) else ring_0 k` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RH_VIEW_PURE_EQ THEN
        EXISTS_TAC `rh_graded_degree_view (b:(K)rh_graded)` THEN
        ASM_SMT_TAC[RH_GRADED_DEGREE_VIEW_SEPARATES; rh_view_le; RH_VIEW_REL_COMAP;
          RH_VIEW_REL_PROD];
        ALL_TAC] THEN
      ASM_SMT_TAC[RH_VIEW_REL_PROD; TR_BASIC_IXPROD_FST_SND; RH_GRADED_KERNEL_DECODE_INJ];
      ALL_TAC] THEN
    MATCH_MP_TAC RH_VIEW_PURE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC RH_VIEW_HAS_PURE THENL
     [EXISTS_TAC `vec 0:real^2`; EXISTS_TAC `s:real^2`] THEN
    REWRITE_TAC[rh_view_has; RH_VIEW_REL_PROD; RH_VIEW_REL_CENTER;
                RH_VIEW_REL_ATOM] THEN
    ASM_SMT_TAC[rh_graded_l; TR_BASIC_IXPROD_FST_SND; rh_view_has];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN ixprod (rh_graded_l (b:(K)rh_graded)) Cs
        ==> (A:idx->K) l IN ring_carrier k /\
            (!j. j IN Qs ==> (D:idx->idx->K) l j IN ring_carrier k) /\
            (!d. d IN rh_graded_degrees b
                 ==> rh_graded_coeff (a:(K)rh_graded) l d IN ring_carrier k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded; rh_graded_degrees];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l d e j. l IN ixprod (rh_graded_l (b:(K)rh_graded)) Cs /\
              d IN rh_graded_degrees b /\ j IN Qs
              ==> ring_mul (k:K ring) (rh_graded_coeff (a:(K)rh_graded) l d)
                    (ring_mul k (if d = e then ring_1 k else ring_0 k)
                       (ring_mul k ((A:idx->K) l) ((D:idx->idx->K) l j))) =
                  (if d = e then ring_mul k (rh_graded_coeff a l e)
                                   (ring_mul k (A l) (D l j))
                   else ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{e:(idx->num)#(idx->num)}` THEN
    ASM_SMT_TAC[FINITE_SING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[rh_graded_degrees]] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. l IN ixprod (rh_graded_l (b:(K)rh_graded)) Cs /\ ixfst l = l'
        ==> ring_sum (k:K ring) (rh_graded_degrees b)
              (\d. ring_mul k (rh_graded_coeff (a:(K)rh_graded) l d)
                     (ring_mul k (if d = e then ring_1 k else ring_0 k)
                        (ring_mul k ((A:idx->K) l) ((D:idx->idx->K) l j)))) =
            ring_mul k (rh_graded_coeff a l e) (ring_mul k (A l) (D l j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:idx` THEN STRIP_TAC THEN TRANS_TAC EQ_TRANS `ring_sum (k:K ring)
      (rh_graded_degrees (b:(K)rh_graded)) (\d. if d = e then ring_mul k (rh_graded_coeff
      (a:(K)rh_graded) l e) (ring_mul k ((A:idx->K) l) ((D:idx->idx->K) l j)) else ring_0
      k)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN TRANS_TAC EQ_TRANS `ring_sum (k:K ring) {l | l IN ixprod
    (rh_graded_l (b:(K)rh_graded)) Cs /\ ixfst l = l'} (\l. ring_mul k (rh_graded_coeff
    (a:(K)rh_graded) l e) (ring_mul k ((A:idx->K) l) ((D:idx->idx->K) l j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{l | l IN ixprod (rh_graded_l (b:(K)rh_graded)) Cs /\ ixfst l = l'} =
    IMAGE (\c. ixpair l' c) Cs` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; TR_BASIC_IN_IXPROD] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  SIMP_TAC[RING_SUM_IMAGE; TR_BASIC_IXPAIR; o_DEF] THEN
  TRANS_TAC EQ_TRANS `ring_sum (k:K ring) Cs (\c. ring_mul k (rh_graded_coeff
    (b:(K)rh_graded) l' e) (ring_mul k ((A:idx->K) (ixpair l' c)) ((D:idx->idx->K) (ixpair
    l' c) j)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; rh_graded_degrees];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN Cs ==> ixpair l' c IN ixprod (rh_graded_l (b:(K)rh_graded)) Cs`
  ASSUME_TAC THENL [ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD]; ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_SUM_LMUL (lhand w))) THEN
  ASM_SMT_TAC[RING_MUL; RING_MUL_RID; RING_MUL_RZERO; rh_graded; rh_graded_degrees]);;
