(* ========================================================================= *)
(* The sector calculus API: splitting degrees of a product, the tensor       *)
(* product of graded arrays, and the laws of the pressure for a fixed plane  *)
(* price (rh_graded_laws); the graded law says that they hold for all        *)
(* fields and plane prices.                                                  *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_defs.ml).                                 *)
(*  - The splitting of a degree on the rows ixsum Xs Ys and the taps         *)
(*    ixsum Is Js into a degree on Xs, Is and one on Ys, Js is               *)
(*    rh_graded_split with the inverse rh_graded_split_symm Xs Ys Is Js;     *)
(*    RH_GRADED_SPLIT gives the bijection between the degree sets and the    *)
(*    additivity.                                                            *)
(*  - The product of a and b (labels the ixprod, rows and taps the ixsum of  *)
(*    those of a and b) is rh_graded_prod k a b (k for the multiplication of *)
(*    coefficients); RH_GRADED_PROD is its typing.                           *)
(*  - The laws are the predicate rh_graded_laws k v P for the field k, the   *)
(*    absolute value v and the value function P of the plane price; the      *)
(*    index sets are sets of idx and the arrays satisfy rh_graded k. The     *)
(*    conjuncts are, in this order, the laws called prod, finite, reindex,   *)
(*    label, face, diagonal, kernel, kernel copy, convex, translate, wire;   *)
(*    for a plane price they are proved by RH_GRADED_PRESSURE_PROD,          *)
(*    _FINITE, _REINDEX, _LABEL, _FACE, _DIAGONAL, _KERNEL,                  *)
(*    RH_GRADED_TRANSFORM_PRESSURE (kernel copy),                            *)
(*    RH_GRADED_PRESSURE_CONVEX, _TRANSLATE, _WIRE. Each conjunct is also a  *)
(*    theorem rh_graded_laws k v P ==> law: RH_BOSE_MONO_PROD_FIELD,         *)
(*    _FINITE_FIELD, _REINDEX_FIELD, _LABEL_FIELD, _FACE_FIELD,              *)
(*    _DIAGONAL_FIELD, _KERNEL_FIELD, _KERNEL_COPY_FIELD, _CONVEX_FIELD,     *)
(*    _TRANSLATE_FIELD, _WIRE_FIELD.                                         *)
(*  - Encodings in the laws. Finite: the array has no rows and no taps, and  *)
(*    a nonzero coefficient at some label and degree. Reindex: a BIJ between *)
(*    the label sets and an additive bijection between the degree sets       *)
(*    under which the degree relations correspond (rh_graded_deg_rel, the    *)
(*    relation of the degree view by RH_GRADED_DEGREE_VIEW_REL). Diagonal:   *)
(*    the purity of u is that of u o (rh_graded_decode a) on the degree      *)
(*    view. Label, face, translate: the changed arrays are explicit RhGraded *)
(*    terms. Convex: a real times an extended real is lib_ereal_cmul.        *)
(*    Translate, wire: at most one label.                                    *)
(*  - Kernel and kernel copy: Rs is, as in Tensor/rh_price_view_api.ml, a    *)
(*    set of elements of k of absolute value at most 1; the kernel U takes   *)
(*    values in k and is pure over subring_generated k Rs (for a             *)
(*    nonarchimedean v the generated subring is still integral). The sum     *)
(*    over the degrees is ring_sum over the degree set (with a hypothesis of *)
(*    finite support); the sum over the l with f l = l' is the ring_sum over *)
(*    that finite set. Qs is a set of idx; the copy and the atom are         *)
(*    rh_view_copy (rh_graded_l b) s g and rh_view_atom s Qs, and the sup of *)
(*    views is rh_view_sup B C.                                              *)
(*  - In the diagonal law log (v (u (r e))) occurs where u (r e) is not      *)
(*    ring_0 k (positive argument).                                          *)
(*  - The graded law (the laws for every field k, absolute value v and       *)
(*    plane price P) has no predicate here: it is the theorem RH_GRADED_LAW  *)
(*    (RH/rh_pressure_sector_proof.ml), polymorphic in the field type.       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Splitting degrees of products, and the product of graded arrays.          *)
(* ------------------------------------------------------------------------- *)

let rh_graded_split = new_definition
 `rh_graded_split (d:(idx->num)#(idx->num)) =
    (((\x. FST d (ixinl x)),(\i. SND d (ixinl i))),
     ((\y. FST d (ixinr y)),(\j. SND d (ixinr j))))`;;

let rh_graded_split_symm = new_definition
 `rh_graded_split_symm (Xs:idx->bool) (Ys:idx->bool) (Is:idx->bool)
     (Js:idx->bool)
     (p:((idx->num)#(idx->num))#((idx->num)#(idx->num))) =
    ((\t. if t IN ixsum Xs Ys then ixcase (FST (FST p)) (FST (SND p)) t
          else 0),
     (\t. if t IN ixsum Is Js then ixcase (SND (FST p)) (SND (SND p)) t
          else 0))`;;

let RH_GRADED_PAIR_EQ = prove
 (`!p q:A#B. p = q <=> FST p = FST q /\ SND p = SND q`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ]);;

let RH_GRADED_SPLIT = prove
 (`!Xs Ys Is Js.
        (!d. d IN rh_graded_degs (ixsum Xs Ys) (ixsum Is Js)
             ==> FST (rh_graded_split d) IN rh_graded_degs Xs Is /\
                 SND (rh_graded_split d) IN rh_graded_degs Ys Js /\
                 rh_graded_split_symm Xs Ys Is Js (rh_graded_split d) = d) /\
        (!p. FST p IN rh_graded_degs Xs Is /\ SND p IN rh_graded_degs Ys Js
             ==> rh_graded_split_symm Xs Ys Is Js p IN
                 rh_graded_degs (ixsum Xs Ys) (ixsum Is Js) /\
                 rh_graded_split (rh_graded_split_symm Xs Ys Is Js p) = p) /\
        (!d e. rh_graded_split (rh_graded_deg_add d e) =
               (rh_graded_deg_add (FST (rh_graded_split d))
                                  (FST (rh_graded_split e)),
                rh_graded_deg_add (SND (rh_graded_split d))
                                  (SND (rh_graded_split e))))`,
  REWRITE_TAC[rh_graded_degs; IN_ELIM_THM; rh_graded_split;
              rh_graded_split_symm; rh_graded_deg_add; rh_graded_prod_op;
              rh_graded_fun_op; RH_GRADED_PAIR_EQ; FUN_EQ_THM] THEN
  ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;

let rh_graded_prod = new_definition
 `rh_graded_prod (k:A ring) (a:(A)rh_graded) (b:(A)rh_graded) =
    RhGraded (rh_view_prod (rh_graded_label a) (rh_graded_label b))
             (ixsum (rh_graded_x a) (rh_graded_x b))
             (ixcase (rh_graded_row a) (rh_graded_row b))
             (ixsum (rh_graded_i a) (rh_graded_i b))
             (ixcase (rh_graded_tap a) (rh_graded_tap b))
             (\d. rh_graded_score a (FST (rh_graded_split d)) +
                  rh_graded_score b (SND (rh_graded_split d)))
             (\l d. ring_mul k
                      (rh_graded_coeff a (ixfst l) (FST (rh_graded_split d)))
                      (rh_graded_coeff b (ixsnd l) (SND (rh_graded_split d))))`;;

let RH_GRADED_PROD = prove
 (`!(k:A ring) a b.
        rh_graded k a /\ rh_graded k b
        ==> rh_graded k (rh_graded_prod k a b) /\
            rh_graded_l (rh_graded_prod k a b) =
            ixprod (rh_graded_l a) (rh_graded_l b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_graded; rh_graded_l; rh_graded_prod; rh_graded_label;
              rh_graded_x; rh_graded_i; rh_graded_score; rh_graded_coeff;
              RH_VIEW_REL_PROD] THEN
  ASM_SMT_TAC[RH_GRADED_SPLIT; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXSUM;
    TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The laws.                                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_graded_laws = new_definition
 `rh_graded_laws (k:A ring) (v:A->real)
                 (P:plane_price) <=>
  (!a b. rh_graded k a /\ rh_graded k b
         ==> rh_graded_pressure k (rh_graded_prod k a b) P =
             lib_ereal_add (rh_graded_pressure k a P)
                           (rh_graded_pressure k b P)) /\
  (!a. rh_graded k a /\ rh_graded_x a = {} /\ rh_graded_i a = {} /\
       (?l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a /\
              ~(rh_graded_coeff a l d = ring_0 k))
       ==> rh_graded_pressure k a P =
           lib_ereal (rh_bot_unbot (&0)
             (rh_price_cost k P (rh_view_center (rh_graded_label a))
                (\l. rh_graded_coeff a l rh_graded_deg_zero)))) /\
  (!a b f g.
       rh_graded k a /\ rh_graded k b /\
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
       ==> rh_graded_pressure k a P = rh_graded_pressure k b P) /\
  (!a B. rh_graded k a /\ rh_view_carrier B = rh_graded_l a /\
         rh_view_le (rh_view_center B) (rh_view_center (rh_graded_label a))
         ==> lib_ereal_le
               (rh_graded_pressure k
                  (RhGraded B (rh_graded_x a) (rh_graded_row a) (rh_graded_i a)
                     (rh_graded_tap a) (rh_graded_score a) (rh_graded_coeff a))
                  P)
               (rh_graded_pressure k a P)) /\
  (!a w. rh_graded k a /\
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
               (rh_graded_pressure k a P)) /\
  (!a b r u eta_r.
       rh_graded k a /\ rh_graded k b /\ rh_graded_l b = rh_graded_l a /\
       BIJ r (rh_graded_degrees b) (rh_graded_degrees a) /\
       (!d e. d IN rh_graded_degrees b /\ e IN rh_graded_degrees b
              ==> r (rh_graded_deg_add d e) = rh_graded_deg_add (r d) (r e)) /\
       rh_view_pure k (rh_graded_degree_view a)
         (\c. u (rh_graded_decode a c)) /\
       (!s d e. d IN rh_graded_degrees b /\ e IN rh_graded_degrees b
                ==> (rh_graded_deg_rel b s d e <=>
                     rh_graded_deg_rel a s (r d) (r e))) /\
       rh_view_le (rh_view_center (rh_graded_label b))
                  (rh_view_center (rh_graded_label a)) /\
       (!l e. l IN rh_graded_l b /\ e IN rh_graded_degrees b
              ==> rh_graded_coeff b l e =
                  ring_mul k (rh_graded_coeff a l (r e)) (u (r e))) /\
       (!e. e IN rh_graded_degrees b /\ ~(u (r e) = ring_0 k)
            ==> rh_graded_score b e + log (v (u (r e))) <=
                rh_graded_score a (r e) + eta_r)
       ==> lib_ereal_le (rh_graded_pressure k b P)
             (lib_ereal_add (rh_graded_pressure k a P) (lib_ereal eta_r))) /\
  (!a b Rs U eta_r.
       rh_graded k a /\ rh_graded k b /\ rh_graded_l b = rh_graded_l a /\
       (!x. x IN Rs ==> x IN ring_carrier k /\ v x <= &1) /\
       rh_view_le (rh_view_center (rh_graded_label b))
                  (rh_view_center (rh_graded_label a)) /\
       rh_view_pure (subring_generated k Rs)
         (rh_view_prod (rh_view_center (rh_graded_label a))
            (rh_view_prod (rh_graded_degree_view a) (rh_graded_degree_view b)))
         (\z. U (ixfst z) (rh_graded_decode a (ixfst (ixsnd z)))
                (rh_graded_decode b (ixsnd (ixsnd z)))) /\
       (!l e. l IN rh_graded_l a /\ e IN rh_graded_degrees b
              ==> FINITE {d | d IN rh_graded_degrees a /\
                              ~(ring_mul k (rh_graded_coeff a l d) (U l d e) =
                                ring_0 k)}) /\
       (!l e. l IN rh_graded_l b /\ e IN rh_graded_degrees b
              ==> rh_graded_coeff b l e =
                  ring_sum k (rh_graded_degrees a)
                    (\d. ring_mul k (rh_graded_coeff a l d) (U l d e))) /\
       (!l d e. l IN rh_graded_l a /\ d IN rh_graded_degrees a /\
                e IN rh_graded_degrees b /\
                ~(ring_mul k (rh_graded_coeff a l d) (U l d e) = ring_0 k)
                ==> rh_graded_score b e <= rh_graded_score a d + eta_r)
       ==> lib_ereal_le (rh_graded_pressure k b P)
             (lib_ereal_add (rh_graded_pressure k a P) (lib_ereal eta_r))) /\
  (!a b Rs f B s Qs g U eta_r.
       rh_graded k a /\ rh_graded k b /\
       (!x. x IN Rs ==> x IN ring_carrier k /\ v x <= &1) /\
       (!l. l IN rh_graded_l a ==> f l IN rh_graded_l b) /\
       rh_view_carrier B = rh_graded_l b /\
       rh_view_le (rh_view_comap (rh_graded_l a) B f)
                  (rh_view_center (rh_graded_label a)) /\
       (!l. l IN rh_graded_l b ==> g l IN Qs) /\
       rh_view_le (rh_view_center (rh_graded_label b))
                  (rh_view_sup B (rh_view_copy (rh_graded_l b) s g)) /\
       rh_view_pure (subring_generated k Rs)
         (rh_view_prod (rh_view_center (rh_graded_label a))
            (rh_view_prod (rh_graded_degree_view a)
               (rh_view_prod (rh_graded_degree_view b) (rh_view_atom s Qs))))
         (\z. U (ixfst z) (rh_graded_decode a (ixfst (ixsnd z)))
                (rh_graded_decode b (ixfst (ixsnd (ixsnd z))))
                (ixsnd (ixsnd (ixsnd z)))) /\
       (!l e j. l IN rh_graded_l a /\ e IN rh_graded_degrees b /\ j IN Qs
                ==> FINITE {d | d IN rh_graded_degrees a /\
                                ~(ring_mul k (rh_graded_coeff a l d)
                                    (U l d e j) = ring_0 k)}) /\
       (!l' e j. l' IN rh_graded_l b /\ e IN rh_graded_degrees b /\ j IN Qs
                 ==> (if g l' = j then rh_graded_coeff b l' e else ring_0 k) =
                     ring_sum k {l | l IN rh_graded_l a /\ f l = l'}
                       (\l. ring_sum k (rh_graded_degrees a)
                              (\d. ring_mul k (rh_graded_coeff a l d)
                                     (U l d e j)))) /\
       (!l d e j. l IN rh_graded_l a /\ d IN rh_graded_degrees a /\
                  e IN rh_graded_degrees b /\ j IN Qs /\
                  ~(ring_mul k (rh_graded_coeff a l d) (U l d e j) = ring_0 k)
                  ==> rh_graded_score b e <= rh_graded_score a d + eta_r)
       ==> lib_ereal_le (rh_graded_pressure k b P)
             (lib_ereal_add (rh_graded_pressure k a P) (lib_ereal eta_r))) /\
  (!a b c s t.
       rh_graded k a /\ rh_graded k b /\ rh_graded k c /\
       rh_graded_label c = rh_graded_label a /\
       rh_graded_label c = rh_graded_label b /\
       rh_graded_x a = rh_graded_x c /\ rh_graded_x b = rh_graded_x c /\
       rh_graded_i a = rh_graded_i c /\ rh_graded_i b = rh_graded_i c /\
       (!l d. l IN rh_graded_l c /\ d IN rh_graded_degrees c
              ==> rh_graded_coeff c l d = rh_graded_coeff a l d /\
                  rh_graded_coeff c l d = rh_graded_coeff b l d) /\
       &0 <= s /\ &0 <= t /\ s + t = &1 /\
       (!x. x IN rh_graded_x c
            ==> rh_graded_row c x = s % rh_graded_row a x + t % rh_graded_row b x) /\
       (!i. i IN rh_graded_i c
            ==> rh_graded_tap c i = s % rh_graded_tap a i + t % rh_graded_tap b i) /\
       (!d. d IN rh_graded_degrees c
            ==> rh_graded_score c d <=
                s * rh_graded_score a d + t * rh_graded_score b d)
       ==> lib_ereal_le (rh_graded_pressure k c P)
             (lib_ereal_add (lib_ereal_cmul s (rh_graded_pressure k a P))
                            (lib_ereal_cmul t (rh_graded_pressure k b P)))) /\
  (!a c. rh_graded k a /\
         (!l l'. l IN rh_graded_l a /\ l' IN rh_graded_l a ==> l = l')
         ==> rh_graded_pressure k
               (RhGraded (rh_graded_label a) (rh_graded_x a)
                  (\x. rh_graded_row a x + c) (rh_graded_i a)
                  (\i. rh_graded_tap a i + c) (rh_graded_score a)
                  (rh_graded_coeff a)) P =
             rh_graded_pressure k a P) /\
  (!a x i b.
       rh_graded k a /\
       (!l l'. l IN rh_graded_l a /\ l' IN rh_graded_l a ==> l = l') /\
       ~(rh_graded_l a = {}) /\
       rh_graded_x a = {x} /\ rh_graded_i a = {i} /\
       (!l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a
              ==> rh_graded_coeff a l d =
                  if FST d x = SND d i then ring_1 k else ring_0 k) /\
       b < &0 /\
       (!d. d IN rh_graded_degrees a /\ FST d x = SND d i
            ==> rh_graded_score a d = b * &(FST d x))
       ==> rh_graded_pressure k a P =
           lib_ereal (norm (rh_graded_tap a i - rh_graded_row a x) *
                      log (&1 / (&1 - exp (b / norm (rh_graded_tap a i -
                                                    rh_graded_row a x))))))`;;

let [RH_BOSE_MONO_PROD_FIELD; RH_BOSE_MONO_FINITE_FIELD;
     RH_BOSE_MONO_REINDEX_FIELD; RH_BOSE_MONO_LABEL_FIELD;
     RH_BOSE_MONO_FACE_FIELD; RH_BOSE_MONO_DIAGONAL_FIELD;
     RH_BOSE_MONO_KERNEL_FIELD; RH_BOSE_MONO_KERNEL_COPY_FIELD;
     RH_BOSE_MONO_CONVEX_FIELD; RH_BOSE_MONO_TRANSLATE_FIELD;
     RH_BOSE_MONO_WIRE_FIELD] =
  let th = fst(EQ_IMP_RULE(SPEC_ALL rh_graded_laws)) in
  map (fun c -> GEN_ALL(DISCH_ALL c)) (CONJUNCTS(UNDISCH th));;
