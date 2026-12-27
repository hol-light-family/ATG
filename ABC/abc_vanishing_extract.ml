(* ========================================================================= *)
(* A coefficient-extraction transform, used twice in the proof of the        *)
(* target lemma: abc_vanishing_extract p s r u dl m f is the coefficient of  *)
(* m in f(u X + delta), with u and delta Witt vectors of polynomials in      *)
(* auxiliary variables. Its evaluation (ABC_VANISHING_WAEVAL_EXTRACT_POLY),  *)
(* compatibility with a linear change (ABC_VANISHING_PULL_EXTRACT), the      *)
(* restriction abc_vanishing_affine to the chart (T,1), the slices           *)
(* abc_vanishing_slice (scaling by a formal Witt variable) of which one      *)
(* survives on the chart (ABC_VANISHING_EXISTS_SLICE), and the scaled        *)
(* invariant differentiation abc_vanishing_scaled_diff with its evaluation   *)
(* (ABC_VANISHING_WAEVAL_SCALED_DIFF).                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_count_pull.ml and ABC/abc_witt_weights_coeff_l.ml. *)
(*   The auxiliary variables have the type S, the Witt vectors of f are      *)
(*   indexed by the type I (num, with the indices i < 2, for two vectors),   *)
(*   and the variables of a point of evaluation have the type T. u is an     *)
(*   element of abc_witt_w p s (poly_ring r (:S)), delta is                  *)
(*   dl:I->num->(S->num)->A, the monomial m is m:S->num, and f is in         *)
(*   ring_carrier(abc_witt_wp r s) (for two vectors in the slot ring         *)
(*   poly_ring r (abc_count_slot s)).                                        *)
(* - The auxiliary variables and the Witt variables are the two summands     *)
(*   of the variable type S+(I#num): the renamings are                       *)
(*   tr_mv_polynomial_rename r INL and tr_mv_polynomial_rename r INR,        *)
(*   applied slotwise (o); the coefficient of m in the left block is         *)
(*   abc_witt_coeff_l m; the coefficient of f at m is f m. The Witt ring of  *)
(*   the substituted vectors is abc_witt_w p s (poly_ring r (:S+(I#num))).   *)
(* - The transforms are abc_vanishing_extract p s r u dl m f,                *)
(*   abc_vanishing_affine p s r f, abc_vanishing_slice p s r n f and         *)
(*   abc_vanishing_scaled_diff p s r v n f. The Witt variable of the chart   *)
(*   is abc_witt_wx r s one (indexed by the type 1); the zero vector is the  *)
(*   constant function with value the zero of the Witt ring.                 *)
(* - ABC_VANISHING_PULL_EXTRACT: the equation of vectors (the matrix c       *)
(*   applied to eta_v is dl) is required at the indices i < 2.               *)
(*   ABC_VANISHING_EXISTS_SLICE: the multi-index n has finite support with   *)
(*   slots below s.                                                          *)
(* - That r is a domain is integral_domain r; characteristic p is            *)
(*   ring_char r = p.                                                        *)
(* - As everywhere with the Witt ring (ABC/abc_witt_vec.ml): ~(p = 2).       *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 49 of the 52 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_count_pull.ml";;
needs "ABC/abc_witt_basic.ml";;
needs "ABC/abc_witt_weights_coeff_l.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Extraction of the coefficient m in f(u X + delta).                        *)
(* ------------------------------------------------------------------------- *)

let abc_vanishing_extract = new_definition
 `abc_vanishing_extract p s (r:A ring) (u:num->(S->num)->A)
                        (dl:I->num->(S->num)->A) (m:S->num)
                        (f:(I#num->num)->A) =
    abc_witt_coeff_l m
      (abc_witt_waeval (r,poly_ring r (:S+(I#num))) (poly_const r)
         (\i. ring_add (abc_witt_w p s (poly_ring r (:S+(I#num))))
                (ring_mul (abc_witt_w p s (poly_ring r (:S+(I#num))))
                   (tr_mv_polynomial_rename r (INL:S->S+(I#num)) o u)
                   (tr_mv_polynomial_rename r (INR:I#num->S+(I#num)) o
                    abc_witt_wx r s i))
                (tr_mv_polynomial_rename r (INL:S->S+(I#num)) o dl i)) f)`;;

let ABC_VANISHING_WAEVAL_IN_POLY = prove
 (`!(r:A ring) (vs:K#num->bool) (t:W->bool) (X:K->num->(W->num)->A) f.
        f IN ring_carrier(poly_ring r vs) /\
        (!i j. (i,j) IN vs ==> X i j IN ring_carrier(poly_ring r t))
        ==> abc_witt_waeval (r,poly_ring r (:W)) (poly_const r) X f IN
            ring_carrier(poly_ring r t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_waeval] THEN
  SUBGOAL_THEN
   `poly_extend (r,poly_ring r (:W)) (poly_const r)
      (\v. (X:K->num->(W->num)->A) (FST v) (SND v)) f =
    poly_extend (r,poly_ring r (:W)) (poly_const r)
      (\v. if v IN vs then X (FST v) (SND v) else poly_0 r) f`
  SUBST1_TAC THENL
   [MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `vs:K#num->bool` THEN
    ASM_SMT_TAC[POLY_RING_MONO];
    ASM_SMT_TAC[POLY_EXTEND_IN_SUBRING; POLY_RING_SUBRING_OF_POLY_RING; POLY_CONST;
      POLY_MONOMIAL_IN_CARRIER; ABC_COUNT_PULL_POLY_0]]);;

let ABC_VANISHING_RENAME_IN_POLY = prove
 (`!(r:A ring) (f:V->W) (su:V->bool) q.
        q IN ring_carrier(poly_ring r su)
        ==> tr_mv_polynomial_rename r f q IN
            ring_carrier(poly_ring r (IMAGE f su))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_mv_polynomial_rename] THEN
  SUBGOAL_THEN
   `poly_extend (r,poly_ring r (:W)) (poly_const r)
      (\i. poly_var (r:A ring) ((f:V->W) i)) (q:(V->num)->A) =
    poly_extend (r,poly_ring r (:W)) (poly_const r)
      (\i. if i IN su then poly_var r (f i) else poly_0 r) q`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[POLY_EXTEND_EQ; POLY_VAR_UNIV];
    ASM_SMT_TAC[POLY_EXTEND_IN_SUBRING; POLY_RING_SUBRING_OF_POLY_RING; POLY_CONST;
      POLY_MONOMIAL_IN_CARRIER; ABC_COUNT_PULL_POLY_0; POLY_VAR; FUN_IN_IMAGE]]);;

let ABC_VANISHING_RENAME_0 = prove
 (`!(r:A ring) (f:V->W).
        tr_mv_polynomial_rename r f (poly_0 r) = poly_0 r`,
  ASM_SMT_TAC[POLY_CONST_0; TR_MV_POLYNOMIAL_RENAME_CONST; RING_0]);;

let ABC_VANISHING_POLY_RING_0 = prove
 (`!(r:A ring) (s:V->bool). ring_0(poly_ring r s) = poly_0 r`,
  REWRITE_TAC[POLY_RING]);;

let ABC_VANISHING_W_RENAME_IN = prove
 (`!p s (r:A ring) (f:V->W) (su:V->bool) t x.
        prime p /\ ~(p = 2) /\ IMAGE f su SUBSET t /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r su))
        ==> (tr_mv_polynomial_rename r f o x) IN
            ring_carrier(abc_witt_w p s (poly_ring r t))`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; o_THM; ABC_VANISHING_POLY_RING_0; ABC_VANISHING_RENAME_0;
    POLY_RING_MONO; ABC_VANISHING_RENAME_IN_POLY]);;

let ABC_VANISHING_WX_IN = prove
 (`!p s (r:A ring) (i:I) (tv:I#num->bool).
        prime p /\ ~(p = 2) /\ (!j. j < s ==> (i,j) IN tv)
        ==> abc_witt_wx r s i IN
            ring_carrier(abc_witt_w p s (poly_ring r tv))`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; abc_witt_wx; ABC_COUNT_PULL_POLY_0; POLY_VAR;
    ABC_VANISHING_POLY_RING_0]);;

let ABC_VANISHING_SUBST_VEC_IN = prove
 (`!p s (r:A ring) (u:num->(S->num)->A) (x:num->(T->num)->A) d su tv.
        prime p /\ ~(p = 2) /\
        u IN ring_carrier(abc_witt_w p s (poly_ring r su)) /\
        d IN ring_carrier(abc_witt_w p s (poly_ring r su)) /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r tv))
        ==> ring_add (abc_witt_w p s (poly_ring r (:S+T)))
              (ring_mul (abc_witt_w p s (poly_ring r (:S+T)))
                 (tr_mv_polynomial_rename r (INL:S->S+T) o u)
                 (tr_mv_polynomial_rename r (INR:T->S+T) o x))
              (tr_mv_polynomial_rename r (INL:S->S+T) o d) IN
            ring_carrier(abc_witt_w p s
              (poly_ring r (IMAGE INL su UNION IMAGE INR tv)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `tt = IMAGE (INL:S->S+T) su UNION IMAGE (INR:T->S+T) tv` THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `tt:S+T->bool`; `(:S+T)`]
    ABC_COUNT_PULL_W_INCL) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_ADD; RING_ADD; RING_MUL;
    ABC_VANISHING_W_RENAME_IN]);;

let ABC_VANISHING_COEFF_L_IN_POLY = prove
 (`!(r:A ring) (su:V->bool) (tv:W->bool) g m.
        g IN ring_carrier(poly_ring r (IMAGE INL su UNION IMAGE INR tv))
        ==> abc_witt_coeff_l m g IN ring_carrier(poly_ring r tv)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_POLY_RING_CARRIER] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ABC_WITT_COEFF_L_POLYNOMIAL; poly_vars; SUBSET; IN_UNIONS;
    IN_ELIM_THM] THEN
  X_GEN_TAC `v:W` THEN
  DISCH_THEN(X_CHOOSE_THEN `t:W->bool` MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:W->num` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  UNDISCH_TAC `~(abc_witt_coeff_l (m:V->num) (g:((V+W)->num)->A) b =
                 ring_0 r)` THEN
  REWRITE_TAC[ABC_WITT_COEFF_COEFF_L] THEN DISCH_TAC THEN
  UNDISCH_TAC `poly_vars r (g:((V+W)->num)->A) SUBSET
               IMAGE INL su UNION IMAGE INR (tv:W->bool)` THEN
  REWRITE_TAC[poly_vars; SUBSET; IN_UNIONS; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `INR v:V+W`) THEN ASM_SMT_TAC[TR_SUM_ELIM_MONOMIAL_VARS; IN_IMAGE]);;

let ABC_VANISHING_EXTRACT_IN_POLY = prove
 (`!p s (r:A ring) (u:num->(S->num)->A) (dl:I->num->(S->num)->A) m f
    (vs:I#num->bool).
        prime p /\ ~(p = 2) /\
        (!i j k. (i,j) IN vs /\ k < s ==> (i,k) IN vs) /\
        u IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        (!i j. (i,j) IN vs
               ==> dl i IN ring_carrier(abc_witt_w p s (poly_ring r (:S)))) /\
        f IN ring_carrier(poly_ring r vs)
        ==> abc_vanishing_extract p s r u dl m f IN
            ring_carrier(poly_ring r vs)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_vanishing_extract] THEN
  MATCH_MP_TAC ABC_VANISHING_COEFF_L_IN_POLY THEN
  EXISTS_TAC `(:S)` THEN
  MATCH_MP_TAC ABC_VANISHING_WAEVAL_IN_POLY THEN
  EXISTS_TAC `vs:I#num->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN ASM_SMT_TAC[ABC_VANISHING_SUBST_VEC_IN;
    ABC_VANISHING_WX_IN]);;

let ABC_VANISHING_EXTRACT_SLOT = prove
 (`!p s (r:A ring) (u:num->(S->num)->A) dl m f.
        prime p /\ ~(p = 2) /\
        u IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        (!i. i < 2
             ==> dl i IN ring_carrier(abc_witt_w p s (poly_ring r (:S)))) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_vanishing_extract p s r u dl m f IN
            ring_carrier(poly_ring r (abc_count_slot s))`,
  ASM_SIMP_TAC[ABC_VANISHING_EXTRACT_IN_POLY; ABC_COUNT_PULL_IN_SLOT]);;

let ABC_VANISHING_WAEVAL_EQ = prove
 (`!(r:A ring) (a:B ring) h h' (x:K->num->B) y (vs:K#num->bool) f.
        (!c. c IN ring_carrier r ==> h c = h' c) /\
        (!i j. (i,j) IN vs ==> x i j IN ring_carrier a /\ x i j = y i j) /\
        f IN ring_carrier(poly_ring r vs)
        ==> abc_witt_waeval (r,a) h x f = abc_witt_waeval (r,a) h' y f`,
  ASM_SMT_TAC[abc_witt_waeval; POLY_EXTEND_EQ]);;

let ABC_VANISHING_HOM_RENAME = prove
 (`!(r:A ring) (b:B ring) h (g:((W->num)->A)->B) (f:V->W) q.
        ring_homomorphism(r,b) h /\
        ring_homomorphism(poly_ring r (:W),b) g /\
        (!c. c IN ring_carrier r ==> g (poly_const r c) = h c) /\
        q IN ring_carrier(poly_ring r (:V))
        ==> g (tr_mv_polynomial_rename r f q) =
            poly_extend (r,b) h (\i. g (poly_var r (f i))) q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_mv_polynomial_rename] THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:W)`; `b:B ring`;
                 `poly_const (r:A ring):A->(W->num)->A`; `(:V)`;
                 `\i. poly_var (r:A ring) ((f:V->W) i)`;
                 `g:((W->num)->A)->B`; `q:(V->num)->A`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; SUBSET; FORALL_IN_IMAGE;
                  POLY_VAR_UNIV] THEN
  ASM_SMT_TAC[POLY_EXTEND_EQ; o_THM; RING_HOMOMORPHISM_IN_CARRIER; POLY_VAR_UNIV]);;

let ABC_VANISHING_MAP_RENAME_W = prove
 (`!p s (r:A ring) (b:B ring) h (g:((W->num)->A)->B) (e:V->W) z.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,b) h /\
        ring_homomorphism(poly_ring r (:W),b) g /\
        (!c. c IN ring_carrier r ==> g (poly_const r c) = h c) /\
        z IN ring_carrier(abc_witt_w p s (poly_ring r (:V)))
        ==> g o (tr_mv_polynomial_rename r e o z) =
            (\j. poly_extend (r,b) h (\i. g (poly_var r (e i))) (z j))`,
  ASM_SMT_TAC[o_THM; ABC_VANISHING_HOM_RENAME; ABC_WITT_W_SLOT_IN_CARRIER]);;

let ABC_VANISHING_W_RENAME_UNIV = prove
 (`!p s (r:A ring) (f:V->W) x.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r (:V)))
        ==> (tr_mv_polynomial_rename r f o x) IN
            ring_carrier(abc_witt_w p s (poly_ring r (:W)))`,
  ASM_SMT_TAC[ABC_WITT_W_MAP_IN_CARRIER; TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM]);;

let ABC_VANISHING_MAP_SUBST_VEC = prove
 (`!p s (r:A ring) (b:B ring) h (g:((S+T->num)->A)->B) u x d.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,b) h /\
        ring_homomorphism(poly_ring r (:S+T),b) g /\
        (!c. c IN ring_carrier r ==> g (poly_const r c) = h c) /\
        u IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r (:T))) /\
        d IN ring_carrier(abc_witt_w p s (poly_ring r (:S)))
        ==> g o ring_add (abc_witt_w p s (poly_ring r (:S+T)))
                  (ring_mul (abc_witt_w p s (poly_ring r (:S+T)))
                     (tr_mv_polynomial_rename r INL o u)
                     (tr_mv_polynomial_rename r INR o x))
                  (tr_mv_polynomial_rename r INL o d) =
            ring_add (abc_witt_w p s b)
              (ring_mul (abc_witt_w p s b)
                 (\j. poly_extend (r,b) h (\i. g (poly_var r (INL i))) (u j))
                 (\j. poly_extend (r,b) h (\i. g (poly_var r (INR i))) (x j)))
              (\j. poly_extend (r,b) h (\i. g (poly_var r (INL i))) (d j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:S+T)`; `b:B ring`;
                 `g:((S+T->num)->A)->B`] ABC_WITT_W_MAP) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_MUL;
    ABC_VANISHING_MAP_RENAME_W; ABC_VANISHING_W_RENAME_UNIV]);;

let ABC_VANISHING_W_ADD_SLOT_IN = prove
 (`!p s (R:B ring) x y j.
        prime p /\ ~(p = 2)
        ==> ring_add (abc_witt_w p s R) x y j IN ring_carrier R`,
  SIMP_TAC[ABC_WITT_W] THEN ASM_SMT_TAC[POLY_EXTEND; RING_0]);;

let ABC_VANISHING_EXTEND_WX = prove
 (`!(r:A ring) (b:B ring) h (e:I#num->B) s i.
        ring_homomorphism(r,b) h /\ (!v. e v IN ring_carrier b)
        ==> (\j. poly_extend (r,b) h e (abc_witt_wx r s i j)) =
            (\j. if j < s then e (i,j) else ring_0 b)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[abc_witt_wx] THEN ASM_SMT_TAC[POLY_EXTEND_VAR; POLY_CONST_0;
    POLY_EXTEND_CONST; RING_0; RING_HOMOMORPHISM_0]);;

let ABC_VANISHING_EXTEND_ID_W = prove
 (`!p s (r:A ring) (x:num->(S->num)->A).
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r (:S)))
        ==> (\j. poly_extend (r,poly_ring r (:S)) (poly_const r) (poly_var r)
                   (x j)) = x`,
  ASM_SMT_TAC[POLY_EXTEND_ID; ABC_WITT_W_SLOT_IN_CARRIER]);;

let ABC_VANISHING_CONST_W_EQ = prove
 (`!p s (r:A ring) (t:V->bool) (y:num->A).
        prime p /\ ~(p = 2) /\ y IN ring_carrier(abc_witt_w p s r)
        ==> (\j. if j < s then poly_const r (y j) else ring_0 (poly_ring r t)) =
            poly_const r o y`,
  ASM_SMT_TAC[o_THM; ABC_VANISHING_POLY_RING_0; ABC_WITT_W_SLOT_GE; POLY_CONST_0]);;

let ABC_VANISHING_WAEVAL_EXTRACT = prove
 (`!p s (r:A ring) (u:num->(S->num)->A) (dl:I->num->(S->num)->A) m f
    (x:I->num->A).
        prime p /\ ~(p = 2) /\
        u IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        (!i. dl i IN ring_carrier(abc_witt_w p s (poly_ring r (:S)))) /\
        (!i. x i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_waeval (r,r) I x (abc_vanishing_extract p s r u dl m f) =
            abc_witt_waeval (r,poly_ring r (:S)) (poly_const r)
              (\i. ring_add (abc_witt_w p s (poly_ring r (:S)))
                     (ring_mul (abc_witt_w p s (poly_ring r (:S)))
                        u (poly_const r o x i))
                     (dl i)) f m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_vanishing_extract] THEN
  CONV_TAC(LAND_CONV(REWR_CONV abc_witt_waeval)) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_WITT_AEVAL_COEFF_L_COEFF o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_I; ABC_WITT_WAEVAL_IN_CARRIER; IN_POLY_RING_CARRIER;
     ABC_WITT_W_SLOT_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[I_O_ID] THEN AP_THM_TAC THEN
  ABBREV_TAC `G = poly_extend (r,poly_ring r (:S)) (poly_const r)
     (tr_sum_elim (poly_var r)
        (\i. poly_const (r:A ring) ((x:I->num->A) (FST i) (SND i))))` THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (:S+(I#num)),poly_ring r (:S))
                     (G:((S+(I#num)->num)->A)->(S->num)->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; FORALL_SUM_THM; tr_sum_elim;
                IN_UNIV; POLY_VAR_UNIV; POLY_CONST] THEN
    ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:S+(I#num))`;
                 `poly_ring (r:A ring) (:S)`;
                 `poly_const (r:A ring):A->(S+(I#num)->num)->A`;
                 `G:((S+(I#num)->num)->A)->(S->num)->A`]
    (INST_TYPE [`:I`,`:V`] ABC_WITT_ALG_HOM_WAEVAL)) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
    lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_VANISHING_W_ADD_SLOT_IN; ABC_WITT_WP_RING_POLYNOMIAL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ABC_VANISHING_WAEVAL_EQ THEN
  EXISTS_TAC `{v:I#num | SND v < s}` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_witt_wp]) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[o_THM; POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r
         ==> (G:((S+(I#num)->num)->A)->(S->num)->A) (poly_const r c) =
             poly_const r c) /\
    (!a:S. G (poly_var r (INL a)) = poly_var r a) /\
    (!v:I#num. G (poly_var r (INR v)) =
               poly_const r ((x:I->num->A) (FST v) (SND v)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SMT_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR; tr_sum_elim;
     RING_HOMOMORPHISM_POLY_CONST; POLY_VAR_UNIV; POLY_CONST; ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `poly_ring (r:A ring) (:S)`;
                 `poly_const (r:A ring):A->(S->num)->A`;
                 `G:((S+(I#num)->num)->A)->(S->num)->A`]
    (INST_TYPE [`:I#num`,`:T`] ABC_VANISHING_MAP_SUBST_VEC)) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i j. (x:I->num->A) i j IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABC_WITT_W_SLOT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER; ETA_AX; ABC_VANISHING_EXTEND_ID_W;
               ABC_VANISHING_EXTEND_WX; RING_HOMOMORPHISM_POLY_CONST;
               POLY_CONST; ABC_VANISHING_CONST_W_EQ;
               ABC_VANISHING_W_ADD_SLOT_IN]);;

let ABC_VANISHING_RENAME_IN_UNIV = prove
 (`!(r:A ring) (f:V->W) q.
        tr_mv_polynomial_rename r f q IN ring_carrier(poly_ring r (:W))`,
  REWRITE_TAC[tr_mv_polynomial_rename; POLY_EXTEND]);;

let ABC_VANISHING_EXTEND_RENAME_EQ = prove
 (`!(r:A ring) (f:V->W) (z:num->(V->num)->A).
        (\j. poly_extend (r,poly_ring r (:W)) (poly_const r)
               (\a. poly_var r (f a)) (z j)) =
        tr_mv_polynomial_rename r f o z`,
  ASM_SMT_TAC[o_THM; tr_mv_polynomial_rename]);;

let ABC_VANISHING_RENAME_W_EQ = prove
 (`!p s (r:A ring) (f:V->W) (t:W->bool) (y:num->(V->num)->A).
        prime p /\ ~(p = 2) /\
        y IN ring_carrier(abc_witt_w p s (poly_ring r (:V)))
        ==> (\j. if j < s then tr_mv_polynomial_rename r f (y j)
                 else ring_0 (poly_ring r t)) =
            tr_mv_polynomial_rename r f o y`,
  ASM_SMT_TAC[o_THM; ABC_VANISHING_POLY_RING_0; ABC_WITT_W_SLOT_GE; ABC_VANISHING_RENAME_0]);;

let ABC_VANISHING_WAEVAL_EXTRACT_POLY = prove
 (`!p s (r:A ring) (u:num->(S->num)->A) (dl:I->num->(S->num)->A) m f
    (x:I->num->(T->num)->A).
        prime p /\ ~(p = 2) /\
        u IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        (!i. dl i IN ring_carrier(abc_witt_w p s (poly_ring r (:S)))) /\
        (!i. x i IN ring_carrier(abc_witt_w p s (poly_ring r (:T)))) /\
        f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_waeval (r,poly_ring r (:T)) (poly_const r) x
              (abc_vanishing_extract p s r u dl m f) =
            abc_witt_coeff_l m
              (abc_witt_waeval (r,poly_ring r (:S+T)) (poly_const r)
                 (\i. ring_add (abc_witt_w p s (poly_ring r (:S+T)))
                        (ring_mul (abc_witt_w p s (poly_ring r (:S+T)))
                           (tr_mv_polynomial_rename r (INL:S->S+T) o u)
                           (tr_mv_polynomial_rename r (INR:T->S+T) o x i))
                        (tr_mv_polynomial_rename r (INL:S->S+T) o dl i)) f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_vanishing_extract] THEN
  CONV_TAC(LAND_CONV(REWR_CONV abc_witt_waeval)) THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (REWRITE_RULE[I_O_ID] (ISPECL [`r:A ring`; `r:A ring`; `I:A->A`]
        ABC_WITT_AEVAL_COEFF_L)) o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_I; ABC_WITT_WAEVAL_IN_CARRIER; IN_POLY_RING_CARRIER;
     ABC_WITT_W_SLOT_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  ABBREV_TAC `G = poly_extend (r,poly_ring r (:S+T)) (poly_const r)
     (tr_sum_elim (\i. poly_var r (INL i:S+T))
        (\i. tr_mv_polynomial_rename (r:A ring) (INR:T->S+T)
               ((x:I->num->(T->num)->A) (FST i) (SND i))))` THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (:S+(I#num)),poly_ring r (:S+T))
                     (G:((S+(I#num)->num)->A)->(S+T->num)->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST;
      FORALL_SUM_THM; tr_sum_elim; POLY_VAR_UNIV; ABC_VANISHING_RENAME_IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:S+(I#num))`;
                 `poly_ring (r:A ring) (:S+T)`;
                 `poly_const (r:A ring):A->(S+(I#num)->num)->A`;
                 `G:((S+(I#num)->num)->A)->(S+T->num)->A`]
    (INST_TYPE [`:I`,`:V`] ABC_WITT_ALG_HOM_WAEVAL)) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
    lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_VANISHING_W_ADD_SLOT_IN; ABC_WITT_WP_RING_POLYNOMIAL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ABC_VANISHING_WAEVAL_EQ THEN
  EXISTS_TAC `{v:I#num | SND v < s}` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_witt_wp]) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r
         ==> (G:((S+(I#num)->num)->A)->(S+T->num)->A) (poly_const r c) =
             poly_const r c) /\
    (!a:S. G (poly_var r (INL a)) = poly_var r (INL a)) /\
    (!v:I#num. G (poly_var r (INR v)) =
               tr_mv_polynomial_rename r (INR:T->S+T)
                 ((x:I->num->(T->num)->A) (FST v) (SND v)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SMT_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR; tr_sum_elim;
     RING_HOMOMORPHISM_POLY_CONST; POLY_VAR_UNIV; ABC_VANISHING_RENAME_IN_UNIV];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `poly_ring (r:A ring) (:S+T)`;
                 `poly_const (r:A ring):A->(S+T->num)->A`;
                 `G:((S+(I#num)->num)->A)->(S+T->num)->A`]
    (INST_TYPE [`:I#num`,`:T`] ABC_VANISHING_MAP_SUBST_VEC)) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_WX_IN_CARRIER; ABC_VANISHING_EXTEND_RENAME_EQ;
    ABC_VANISHING_EXTEND_WX; ABC_VANISHING_RENAME_IN_UNIV; ABC_VANISHING_RENAME_W_EQ;
    ABC_VANISHING_W_ADD_SLOT_IN; ETA_AX]);;

let ABC_VANISHING_EXTRACT_CONGR = prove
 (`!p s (r:A ring) (u:num->(S->num)->A) (dl:num->num->(S->num)->A) dl' m f.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        (!i. i < 2 ==> dl i = dl' i)
        ==> abc_vanishing_extract p s r u dl m f =
            abc_vanishing_extract p s r u dl' m f`,
  ASM_SMT_TAC[abc_vanishing_extract; ABC_COUNT_PULL_SLOT_EQ; ABC_VANISHING_W_ADD_SLOT_IN]);;

let ABC_VANISHING_WAEVAL_EXTRACT_POLY_SLOT = prove
 (`!p s (r:A ring) (u:num->(S->num)->A) (dl:num->num->(S->num)->A) m f
    (x:num->num->(T->num)->A).
        prime p /\ ~(p = 2) /\
        u IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        (!i. i < 2
             ==> dl i IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
                 x i IN ring_carrier(abc_witt_w p s (poly_ring r (:T)))) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_witt_waeval (r,poly_ring r (:T)) (poly_const r) x
              (abc_vanishing_extract p s r u dl m f) =
            abc_witt_coeff_l m
              (abc_witt_waeval (r,poly_ring r (:S+T)) (poly_const r)
                 (\i. ring_add (abc_witt_w p s (poly_ring r (:S+T)))
                        (ring_mul (abc_witt_w p s (poly_ring r (:S+T)))
                           (tr_mv_polynomial_rename r (INL:S->S+T) o u)
                           (tr_mv_polynomial_rename r (INR:T->S+T) o x i))
                        (tr_mv_polynomial_rename r (INL:S->S+T) o dl i)) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `s:num`; `r:A ring`; `u:num->(S->num)->A`;
    `dl:num->num->(S->num)->A`;
    `\i. if i < 2 then (dl:num->num->(S->num)->A) i
         else ring_0(abc_witt_w p s (poly_ring (r:A ring) (:S)))`;
    `m:S->num`; `f:(num#num->num)->A`] ABC_VANISHING_EXTRACT_CONGR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `abc_witt_waeval (r,poly_ring r (:T)) (poly_const r)
      (\i. if i < 2 then (x:num->num->(T->num)->A) i
           else ring_0(abc_witt_w p s (poly_ring (r:A ring) (:T))))
      (abc_vanishing_extract p s r (u:num->(S->num)->A)
        (\i. if i < 2 then (dl:num->num->(S->num)->A) i
             else ring_0(abc_witt_w p s (poly_ring r (:S)))) m f)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_COUNT_PULL_SLOT_EQ THEN EXISTS_TAC `s:num` THEN
    ASM_SMT_TAC[ABC_VANISHING_EXTRACT_SLOT; ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_VANISHING_WAEVAL_EXTRACT_POLY; RING_0; ABC_COUNT_SLOT_WP; ABC_COUNT_PULL_SLOT_EQ;
    ABC_VANISHING_W_ADD_SLOT_IN]);;

let ABC_VANISHING_APPLY_MAP = prove
 (`!(R:B ring) (g:C->B) (c:num->num->C) v i.
        i < 2
        ==> rmatrix_apply R {j | j < 2} {j | j < 2}
              (rmatrix_map g {j | j < 2} {j | j < 2} c) v i =
            ring_sum R {j | j < 2} (\j. ring_mul R (g (c i j)) (v j))`,
  ASM_SMT_TAC[RMATRIX_APPLY_COMPONENT; RING_SUM_EQ; RMATRIX_MAP_COMPONENT]);;

let ABC_VANISHING_PULL_SUM = prove
 (`!(R:B ring) (k:K->bool) u c a e.
        FINITE k /\ u IN ring_carrier R /\
        (!j. j IN k ==> c j IN ring_carrier R /\ a j IN ring_carrier R /\
                        e j IN ring_carrier R)
        ==> ring_add R (ring_mul R u (ring_sum R k (\j. ring_mul R (c j) (a j))))
                       (ring_sum R k (\j. ring_mul R (c j) (e j))) =
            ring_sum R k
              (\j. ring_mul R (c j) (ring_add R (ring_mul R u (a j)) (e j)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(c:K->B) j IN ring_carrier R /\ (a:K->B) j IN ring_carrier R /\
    (e:K->B) j IN ring_carrier R`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `(u:B) IN ring_carrier R` THEN
  SPEC_TAC(`(c:K->B) j`,`cc:B`) THEN SPEC_TAC(`(a:K->B) j`,`aa:B`) THEN
  SPEC_TAC(`(e:K->B) j`,`ee:B`) THEN
  RING_TAC);;

let ABC_VANISHING_RENAME_CONST_W = prove
 (`!p s (r:A ring) (f:V->W) (y:num->A).
        prime p /\ ~(p = 2) /\ y IN ring_carrier(abc_witt_w p s r)
        ==> tr_mv_polynomial_rename r f o (poly_const r o y) =
            poly_const r o y`,
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; TR_MV_POLYNOMIAL_RENAME_CONST; ABC_WITT_W_SLOT_IN_CARRIER]);;

let ABC_VANISHING_RENAME_LIN = prove
 (`!p s (r:A ring) (f:V->W) (c:num->num->num->A) w i.
        prime p /\ ~(p = 2) /\
        (!j. j < 2 ==> c i j IN ring_carrier(abc_witt_w p s r) /\
                       w j IN ring_carrier(abc_witt_w p s (poly_ring r (:V))))
        ==> tr_mv_polynomial_rename r f o
              ring_sum (abc_witt_w p s (poly_ring r (:V))) {j | j < 2}
                (\j. ring_mul (abc_witt_w p s (poly_ring r (:V)))
                       (poly_const r o c i j) (w j)) =
            ring_sum (abc_witt_w p s (poly_ring r (:W))) {j | j < 2}
                (\j. ring_mul (abc_witt_w p s (poly_ring r (:W)))
                       (poly_const r o c i j)
                       (tr_mv_polynomial_rename r f o w j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:V)`;
                 `poly_ring (r:A ring) (:W)`;
                 `tr_mv_polynomial_rename (r:A ring) (f:V->W)`]
    ABC_WITT_W_MAP) THEN
  ASM_REWRITE_TAC[TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o BETA_RULE o ISPECL
   [`\j. ring_mul (abc_witt_w p s (poly_ring r (:V)))
           ((poly_const (r:A ring):A->(V->num)->A) o (c:num->num->num->A) i j)
           ((w:num->num->(V->num)->A) j)`; `{j:num | j < 2}`] o
    MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; ABC_WITT_W_CONST_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RING_SUM_EQ; o_THM; RING_HOMOMORPHISM_MUL; ABC_WITT_W_CONST_IN_CARRIER;
    ABC_VANISHING_RENAME_CONST_W]);;

let ABC_VANISHING_W_INCL_IN = prove
 (`!p s (r:A ring) (t:V->bool) u x.
        prime p /\ ~(p = 2) /\ t SUBSET u /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r t))
        ==> x IN ring_carrier(abc_witt_w p s (poly_ring r u))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_COUNT_PULL_W_INCL) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let ABC_VANISHING_SUBST_VEC_CARRIER = prove
 (`!p s (r:A ring) (u:num->(S->num)->A) (x:num->(T->num)->A) d.
        prime p /\ ~(p = 2) /\
        u IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        d IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r (:T)))
        ==> ring_add (abc_witt_w p s (poly_ring r (:S+T)))
              (ring_mul (abc_witt_w p s (poly_ring r (:S+T)))
                 (tr_mv_polynomial_rename r (INL:S->S+T) o u)
                 (tr_mv_polynomial_rename r (INR:T->S+T) o x))
              (tr_mv_polynomial_rename r (INL:S->S+T) o d) IN
            ring_carrier(abc_witt_w p s (poly_ring r (:S+T)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_VANISHING_W_INCL_IN THEN
  EXISTS_TAC `IMAGE (INL:S->S+T) (:S) UNION IMAGE (INR:T->S+T) (:T)` THEN
  ASM_SIMP_TAC[SUBSET_UNIV; ABC_VANISHING_SUBST_VEC_IN]);;

let ABC_VANISHING_PULL_EXTRACT = prove
 (`!p s (r:A ring) (u:num->(S->num)->A) dl eta_v m c f.
        prime p /\ ~(p = 2) /\
        (!a b. a < 2 /\ b < 2 ==> c a b IN ring_carrier(abc_witt_w p s r)) /\
        u IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        (!i. i < 2
             ==> dl i IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
                 eta_v i IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
                 rmatrix_apply (abc_witt_w p s (poly_ring r (:S)))
                   {j | j < 2} {j | j < 2}
                   (rmatrix_map (\y:num->A. poly_const r o y)
                                {j | j < 2} {j | j < 2} c)
                   eta_v i = dl i) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_count_pull p s r c (abc_vanishing_extract p s r u dl m f) =
            abc_vanishing_extract p s r u eta_v m (abc_count_pull p s r c f)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [abc_count_pull] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (INST_TYPE [`:num#num`,`:T`] ABC_VANISHING_WAEVAL_EXTRACT_POLY_SLOT) o
     lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ABC_VANISHING_W_INCL_IN THEN
    EXISTS_TAC `abc_count_slot s` THEN
    ASM_SIMP_TAC[SUBSET_UNIV; ABC_COUNT_PULL_VEC_W];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [abc_vanishing_extract] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[ABC_COUNT_WAEVAL_PULL; RING_HOMOMORPHISM_POLY_CONST; ABC_VANISHING_SUBST_VEC_CARRIER;
    ABC_COUNT_PULL_WX_W2] THEN
  MATCH_MP_TAC ABC_COUNT_PULL_SLOT_EQ THEN EXISTS_TAC `s:num` THEN
  ASM_SIMP_TAC[ABC_VANISHING_W_ADD_SLOT_IN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  AP_THM_TAC THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i < 2`)) THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SIMP_TAC[ABC_VANISHING_APPLY_MAP; ASSUME `i < 2`] THEN
  ASM_SIMP_TAC[ABC_VANISHING_RENAME_LIN; ABC_COUNT_PULL_WX_W2; ABC_VANISHING_PULL_SUM;
    FINITE_NUMSEG_LT; IN_ELIM_THM; ABC_WITT_W_CONST_IN_CARRIER; ABC_VANISHING_W_RENAME_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* Scaling and dehomogenization.                                             *)
(* ------------------------------------------------------------------------- *)

let abc_vanishing_affine = new_definition
 `abc_vanishing_affine p s (r:A ring) (f:(num#num->num)->A) =
        abc_witt_waeval (r,poly_ring r (:1#num)) (poly_const r)
          (abc_count_vec2 (abc_witt_wx r s one)
                          (ring_1 (abc_witt_w p s (poly_ring r (:1#num))))) f`;;

let abc_vanishing_slice = new_definition
 `abc_vanishing_slice p s (r:A ring) (n:1#num->num) (f:(num#num->num)->A) =
        abc_vanishing_extract p s r (abc_witt_wx r s one)
          (\i:num. ring_0 (abc_witt_w p s (poly_ring r (:1#num)))) n f`;;

let ABC_VANISHING_POLY_RING_1 = prove
 (`!(r:A ring) (s:V->bool). ring_1(poly_ring r s) = poly_1 r`,
  REWRITE_TAC[POLY_RING]);;

let ABC_VANISHING_AFFINE_WP = prove
 (`!p s (r:A ring) f.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_vanishing_affine p s r f IN ring_carrier(abc_witt_wp r s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_vanishing_affine; abc_witt_wp] THEN
  MATCH_MP_TAC ABC_VANISHING_WAEVAL_IN_POLY THEN
  EXISTS_TAC `abc_count_slot s` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN DISCH_TAC THEN
  REWRITE_TAC[abc_count_vec2] THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABC_VANISHING_WX_IN THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ASM_SIMP_TAC[ABC_WITT_W_SLOT_ONE] THEN COND_CASES_TAC THEN
    REWRITE_TAC[ABC_VANISHING_POLY_RING_0; ABC_VANISHING_POLY_RING_1;
                ABC_COUNT_PULL_POLY_0] THEN
    REWRITE_TAC[poly_1; POLY_CONST; RING_1]]);;

let ABC_VANISHING_PULL_SLICE = prove
 (`!p s (r:A ring) n f c.
        prime p /\ ~(p = 2) /\
        (!a b. a < 2 /\ b < 2 ==> c a b IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_count_pull p s r c (abc_vanishing_slice p s r n f) =
            abc_vanishing_slice p s r n (abc_count_pull p s r c f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_vanishing_slice] THEN
  MATCH_MP_TAC ABC_VANISHING_PULL_EXTRACT THEN
  ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER; RING_0; ABC_VANISHING_APPLY_MAP] THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV
   [GSYM(ISPECL [`abc_witt_w p s (poly_ring (r:A ring) (:1#num))`;
                 `{j:num | j < 2}`] RING_SUM_0)] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RZERO; ABC_WITT_W_CONST_IN_CARRIER]);;

let ABC_VANISHING_EXTEND_W_0 = prove
 (`!p s (r:A ring) (b:B ring) h (e:V->B) (t:V->bool).
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,b) h
        ==> (\j. poly_extend (r,b) h e
                   (ring_0 (abc_witt_w p s (poly_ring r t)) j)) =
            ring_0 (abc_witt_w p s b)`,
  ASM_SIMP_TAC[ABC_WITT_W; ABC_VANISHING_POLY_RING_0; POLY_EXTEND_0]);;

let ABC_VANISHING_W_TRUNC_EQ = prove
 (`!p s (k:B ring) z.
        prime p /\ ~(p = 2) /\ z IN ring_carrier(abc_witt_w p s k)
        ==> (\j. if j < s then z j else ring_0 k) = z`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `j:num` THEN BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABC_WITT_W_SLOT_GE THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let ABC_VANISHING_EXTEND_W_1 = prove
 (`!p s (r:A ring) (b:B ring) h (e:V->B) (t:V->bool).
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,b) h
        ==> (\j. poly_extend (r,b) h e
                   (ring_1 (abc_witt_w p s (poly_ring r t)) j)) =
            ring_1 (abc_witt_w p s b)`,
  ASM_SMT_TAC[ABC_WITT_W; ABC_VANISHING_POLY_RING_0; ABC_VANISHING_POLY_RING_1;
    POLY_EXTEND_0; poly_1; POLY_EXTEND_CONST; RING_1; RING_HOMOMORPHISM_1]);;

let ABC_VANISHING_W_TRUNC_EQ = prove
 (`!p s (k:B ring) z.
        prime p /\ ~(p = 2) /\ z IN ring_carrier(abc_witt_w p s k)
        ==> (\j. if j < s then z j else ring_0 k) = z`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `j:num` THEN BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABC_WITT_W_SLOT_GE THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let ABC_VANISHING_SLICE_SUBST_NONZERO = prove
 (`!p s (r:A ring) (k:B ring) g f.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ integral_domain r /\
        field k /\ ring_char k = p /\
        ring_monomorphism(poly_ring r (abc_count_slot s),k) g /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\ ~(f = poly_0 r)
        ==> ~(abc_witt_waeval (r,poly_ring r (:(1#num)+(1#num))) (poly_const r)
                (\i. ring_add (abc_witt_w p s (poly_ring r (:(1#num)+(1#num))))
                       (ring_mul (abc_witt_w p s (poly_ring r (:(1#num)+(1#num))))
                          (tr_mv_polynomial_rename r (INL:1#num->(1#num)+(1#num)) o
                           abc_witt_wx r s one)
                          (tr_mv_polynomial_rename r (INR:1#num->(1#num)+(1#num)) o
                           abc_count_vec2 (abc_witt_wx r s one)
                             (ring_1 (abc_witt_w p s (poly_ring r (:1#num)))) i))
                       (tr_mv_polynomial_rename r (INL:1#num->(1#num)+(1#num)) o
                        ring_0 (abc_witt_w p s (poly_ring r (:1#num))))) f =
              poly_0 r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `!i. i < 2
        ==> (g:((num#num->num)->A)->B) o abc_witt_wx r s i IN
            ring_carrier(abc_witt_w p s (k:B ring))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_W_MAP_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (r:A ring) (abc_count_slot s)` THEN
    ASM_SIMP_TAC[ABC_COUNT_PULL_WX_W];
    ALL_TAC] THEN
  ABBREV_TAC `y = (g:((num#num->num)->A)->B) o abc_witt_wx r s 1` THEN
  SUBGOAL_THEN `(y:num->B) IN ring_carrier(abc_witt_w p s (k:B ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[ARITH_RULE `1 < 2`]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (abc_witt_w p s (k:B ring)) y` MP_TAC THENL
   [ASM_SIMP_TAC[ABC_WITT_W_IS_UNIT_IFF; FIELD_UNIT] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER]; ALL_TAC] THEN
    EXPAND_TAC "y" THEN ASM_SIMP_TAC[o_THM; ABC_WITT_SLOT_WX; LE_1] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (abc_count_slot s)`; `k:B ring`;
                   `g:((num#num->num)->A)->B`; `poly_var (r:A ring) (1,0)`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[POLY_VAR; ABC_COUNT_PULL_IN_SLOT; ARITH_RULE `1 < 2`] THEN
    ASM_SMT_TAC[ABC_VANISHING_POLY_RING_0; POLY_CONST_0; POLY_VAR_EQ_CONST;
      INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `yi:num->B` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `t = ring_mul (abc_witt_w p s (k:B ring)) yi
          ((g:((num#num->num)->A)->B) o abc_witt_wx r s 0)` THEN
  SUBGOAL_THEN
   `(t:num->B) IN ring_carrier(abc_witt_w p s (k:B ring)) /\
    ring_mul (abc_witt_w p s k) y t =
    (g:((num#num->num)->A)->B) o abc_witt_wx r s 0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC; RING_MUL_LID; ARITH_RULE `0 < 2`];
    ALL_TAC] THEN
  ABBREV_TAC
   `ev = poly_extend (r,k) ((g:((num#num->num)->A)->B) o poly_const r)
           (tr_sum_elim (\v:1#num. (y:num->B) (SND v))
                        (\v:1#num. (t:num->B) (SND v)))` THEN
  SUBGOAL_THEN
   `ring_homomorphism(r:A ring,k:B ring)
      ((g:((num#num->num)->A)->B) o poly_const r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (:(1#num)+(1#num)),k:B ring)
      (ev:(((1#num)+(1#num)->num)->A)->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; FORALL_SUM_THM; tr_sum_elim;
      ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r
         ==> (ev:(((1#num)+(1#num)->num)->A)->B) (poly_const r c) =
             ((g:((num#num->num)->A)->B) o poly_const r) c) /\
    (!v:1#num. ev (poly_var r (INL v)) = (y:num->B) (SND v)) /\
    (!v:1#num. ev (poly_var r (INR v)) = (t:num->B) (SND v))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN ASM_SMT_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR; tr_sum_elim;
     ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!j. (y:num->B) j IN ring_carrier k) /\
                (!j. (t:num->B) j IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `k:B ring`;
                 `(g:((num#num->num)->A)->B) o poly_const r`;
                 `ev:(((1#num)+(1#num)->num)->A)->B`]
    (INST_TYPE [`:1#num`,`:S`; `:1#num`,`:T`] ABC_VANISHING_MAP_SUBST_VEC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i < 2
        ==> (ev:(((1#num)+(1#num)->num)->A)->B) o
            ring_add (abc_witt_w p s (poly_ring r (:(1#num)+(1#num))))
              (ring_mul (abc_witt_w p s (poly_ring r (:(1#num)+(1#num))))
                 (tr_mv_polynomial_rename r (INL:1#num->(1#num)+(1#num)) o
                  abc_witt_wx r s one)
                 (tr_mv_polynomial_rename r (INR:1#num->(1#num)+(1#num)) o
                  abc_count_vec2 (abc_witt_wx r s one)
                    (ring_1 (abc_witt_w p s (poly_ring r (:1#num)))) i))
              (tr_mv_polynomial_rename r (INL:1#num->(1#num)+(1#num)) o
               ring_0 (abc_witt_w p s (poly_ring r (:1#num)))) =
            (g:((num#num->num)->A)->B) o abc_witt_wx r s i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[abc_count_vec2] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER; RING_0; RING_1; ABC_VANISHING_EXTEND_WX;
      ABC_VANISHING_EXTEND_W_0; ABC_VANISHING_EXTEND_W_1; ABC_VANISHING_W_TRUNC_EQ; RING_ADD_RZERO;
      RING_MUL_RID; ARITH_RULE `0 < 2`] THEN
    SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:((num#num->num)->A)->B) f =
    abc_witt_waeval (r,k) (g o poly_const r) (\i. g o abc_witt_wx r s i) f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_witt_waeval; POLY_EXTEND_UNIQUE; o_THM; ABC_COUNT_PULL_IN_SLOT;
      ABC_WITT_SLOT_WX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ev:(((1#num)+(1#num)->num)->A)->B) (poly_0 r) = ring_0 k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; ABC_VANISHING_POLY_RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial (r:A ring) (f:(num#num->num)->A)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_POLY_RING_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `ev:(((1#num)+(1#num)->num)->A)->B`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:(1#num)+(1#num))`;
                 `k:B ring`;
                 `poly_const (r:A ring):A->((1#num)+(1#num)->num)->A`;
                 `ev:(((1#num)+(1#num)->num)->A)->B`]
    (INST_TYPE [`:num`,`:V`] ABC_WITT_ALG_HOM_WAEVAL)) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
    lhand o rand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_VANISHING_W_ADD_SLOT_IN];
    DISCH_THEN SUBST1_TAC] THEN
  W(fun (asl,w) -> SUBGOAL_THEN
    (mk_eq(lhand(rand w),
      `abc_witt_waeval (r:A ring,k:B ring)
         ((g:((num#num->num)->A)->B) o poly_const r)
         (\i. g o abc_witt_wx r s i) f`)) SUBST1_TAC) THENL
   [MATCH_MP_TAC ABC_VANISHING_WAEVAL_EQ THEN
    EXISTS_TAC `abc_count_slot s` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[o_THM];
      REWRITE_TAC[ABC_COUNT_PULL_IN_SLOT] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check ((=) `(g:((num#num->num)->A)->B) f` o lhand o concl)) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0; ABC_VANISHING_POLY_RING_0]);;

let ABC_VANISHING_COEFF_L_NONZERO = prove
 (`!(r:A ring) (su:V->bool) (tv:W->bool) g.
        g IN ring_carrier(poly_ring r (IMAGE INL su UNION IMAGE INR tv)) /\
        ~(g = poly_0 r)
        ==> ?n. FINITE(monomial_vars n) /\ monomial_vars n SUBSET su /\
                ~(abc_witt_coeff_l n g = poly_0 r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_POLY_RING_CARRIER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [FUN_EQ_THM] THEN
  REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_ZERO_APPLY; NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:(V+W)->num`) THEN
  SUBGOAL_THEN
   `FINITE(monomial_vars(M:(V+W)->num)) /\
    monomial_vars M SUBSET IMAGE INL su UNION IMAGE INR (tv:W->bool)`
  MP_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries; INFINITE; poly_vars; IN_UNIONS];
    ALL_TAC] THEN
  MP_TAC(ISPEC `M:(V+W)->num` TR_SUM_ELIM_COMPONENTS) THEN
  ABBREV_TAC `n = \v:V. (M:(V+W)->num) (INL v)` THEN
  ABBREV_TAC `b = \v:W. (M:(V+W)->num) (INR v)` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[TR_SUM_ELIM_MONOMIAL_FINITE;
              TR_SUM_ELIM_MONOMIAL_VARS] THEN
  STRIP_TAC THEN EXISTS_TAC `n:V->num` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    UNDISCH_TAC `IMAGE INL (monomial_vars (n:V->num)) UNION
                 IMAGE INR (monomial_vars (b:W->num)) SUBSET
                 IMAGE INL (su:V->bool) UNION IMAGE INR (tv:W->bool)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `INL v:V+W`) THEN
    ASM_SMT_TAC[IN_IMAGE];
    ASM_SMT_TAC[ABC_WITT_COEFF_COEFF_L; TR_MV_POLYNOMIAL_COEFF_ZERO_APPLY]]);;

let ABC_VANISHING_W_POLY_0_IN = prove
 (`!p s (r:A ring) (t:V->bool) u.
        prime p /\ ~(p = 2)
        ==> ring_0 (abc_witt_w p s (poly_ring r t)) IN
            ring_carrier(abc_witt_w p s (poly_ring r u))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_0 (abc_witt_w p s (poly_ring (r:A ring) (t:V->bool))) =
    ring_0 (abc_witt_w p s (poly_ring r u))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ABC_WITT_W; ABC_VANISHING_POLY_RING_0]; REWRITE_TAC[RING_0]]);;

let ABC_VANISHING_EXISTS_SLICE = prove
 (`!p s (r:A ring) f.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ integral_domain r /\
        ring_char r = p /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\ ~(f = poly_0 r)
        ==> ?n. FINITE(monomial_vars n) /\
                monomial_vars n SUBSET {v:1#num | SND v < s} /\
                ~(abc_vanishing_affine p s r (abc_vanishing_slice p s r n f) =
                  poly_0 r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n:1#num->num.
        abc_vanishing_affine p s (r:A ring)
          (abc_vanishing_slice p s r n (f:(num#num->num)->A)) =
        abc_witt_coeff_l n
          (abc_witt_waeval (r,poly_ring r (:(1#num)+(1#num))) (poly_const r)
             (\i. ring_add (abc_witt_w p s (poly_ring r (:(1#num)+(1#num))))
                    (ring_mul (abc_witt_w p s (poly_ring r (:(1#num)+(1#num))))
                       (tr_mv_polynomial_rename r (INL:1#num->(1#num)+(1#num)) o
                        abc_witt_wx r s one)
                       (tr_mv_polynomial_rename r (INR:1#num->(1#num)+(1#num)) o
                        abc_count_vec2 (abc_witt_wx r s one)
                          (ring_1 (abc_witt_w p s (poly_ring r (:1#num)))) i))
                    (tr_mv_polynomial_rename r (INL:1#num->(1#num)+(1#num)) o
                     ring_0 (abc_witt_w p s (poly_ring r (:1#num))))) f)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[abc_vanishing_affine; abc_vanishing_slice] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
       (INST_TYPE [`:1#num`,`:T`] ABC_VANISHING_WAEVAL_EXTRACT_POLY) o
       lhand o snd) THEN
    ASM_SMT_TAC[ABC_WITT_WX_IN_CARRIER; RING_0; abc_count_vec2; RING_1; ABC_COUNT_SLOT_WP];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_VANISHING_COEFF_L_NONZERO THEN
  EXISTS_TAC `(:1#num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABC_VANISHING_WAEVAL_IN_POLY THEN
    EXISTS_TAC `abc_count_slot s` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABC_VANISHING_SUBST_VEC_IN THEN
    ASM_SIMP_TAC[ABC_VANISHING_W_POLY_0_IN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABC_VANISHING_WX_IN THEN ASM_SIMP_TAC[IN_ELIM_THM];
      REWRITE_TAC[abc_count_vec2] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER; RING_1]];
    MATCH_MP_TAC
     (INST_TYPE [`:((num#num->num)->A)#((num#num->num)->A)->bool`,`:B`]
        ABC_VANISHING_SLICE_SUBST_NONZERO) THEN
    ASM_SMT_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; INTEGRAL_DOMAIN_POLY_RING;
      FIELD_OF_FRACTIONS_IMP_MONOMORPHISM; RING_CHAR_MONOMORPHIC_IMAGE; RING_CHAR_POLY_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Scaling and differentiation.                                              *)
(* ------------------------------------------------------------------------- *)

let abc_vanishing_scaled_diff = new_definition
 `abc_vanishing_scaled_diff p s (r:A ring) (v:num->A) (n:1#num->num)
                            (f:(num#num->num)->A) =
        abc_vanishing_extract p s r (poly_const r o v)
          (abc_count_vec2 (abc_witt_wx r s one)
                          (ring_0 (abc_witt_w p s (poly_ring r (:1#num)))))
          n f`;;

let ABC_VANISHING_WAEVAL_SCALED_DIFF = prove
 (`!p s (r:A ring) v x y n f.
        prime p /\ ~(p = 2) /\
        v IN ring_carrier(abc_witt_w p s r) /\
        x IN ring_carrier(abc_witt_w p s r) /\
        y IN ring_carrier(abc_witt_w p s r) /\
        ring_mul (abc_witt_w p s r) v y = ring_1 (abc_witt_w p s r) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_witt_waeval (r,r) I (abc_count_vec2 x y)
              (abc_vanishing_scaled_diff p s r v n f) =
            abc_witt_shift p s r (\i:1. ring_mul (abc_witt_w p s r) v x)
              (abc_vanishing_affine p s r f) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_vanishing_scaled_diff] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_VANISHING_WAEVAL_EXTRACT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_WITT_W_CONST_IN_CARRIER; abc_count_vec2] THEN
    ASM_SMT_TAC[ABC_WITT_WX_IN_CARRIER; RING_0; ABC_COUNT_SLOT_WP];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN REWRITE_TAC[abc_vanishing_affine] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (:1#num),poly_ring r (:1#num))
      (abc_witt_shift p s (r:A ring)
         (\i:1. ring_mul (abc_witt_w p s r) v x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_WITT_SHIFT_HOM_FULL THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:1#num)`;
                 `poly_ring (r:A ring) (:1#num)`;
                 `poly_const (r:A ring):A->(1#num->num)->A`;
                 `abc_witt_shift p s (r:A ring)
                    (\i:1. ring_mul (abc_witt_w p s r) v x)`]
    (INST_TYPE [`:num`,`:V`] ABC_WITT_ALG_HOM_WAEVAL)) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
    rand o snd)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[ABC_COUNT_SLOT_WP; ABC_WITT_WP_RING_POLYNOMIAL];
      REWRITE_TAC[abc_count_vec2] THEN REPEAT GEN_TAC THEN
      COND_CASES_TAC THEN
      ASM_MESON_TAC[ABC_WITT_W_SLOT_IN_CARRIER; ABC_WITT_WX_IN_CARRIER;
                    RING_1]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `poly_ring (r:A ring) (:1#num)`;
                 `poly_const (r:A ring):A->(1#num->num)->A`] ABC_WITT_W_MAP) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(fun th ->
    MP_TAC(BETA_RULE(ISPECL [`v:num->A`; `x:num->A`]
      (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
    MP_TAC(BETA_RULE(ISPECL [`v:num->A`; `y:num->A`]
      (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
    MP_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:1#num)`;
                 `poly_ring (r:A ring) (:1#num)`;
                 `abc_witt_shift p s (r:A ring)
                    (\i:1. ring_mul (abc_witt_w p s r) v x)`] ABC_WITT_W_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_1) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`;
                 `\i:1. ring_mul (abc_witt_w p s (r:A ring)) v x`; `one`]
    ABC_WITT_MAP_SHIFT_WX) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_VANISHING_WAEVAL_EQ THEN EXISTS_TAC `abc_count_slot s` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SIMP_TAC[o_THM; ABC_WITT_SHIFT_C]; ALL_TAC] THEN
  REWRITE_TAC[abc_count_vec2] THEN
  ASM_SMT_TAC[ABC_VANISHING_W_ADD_SLOT_IN; RING_ADD_RZERO; RING_1]);;
