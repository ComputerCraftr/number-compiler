theory Five_Reverse_Wake_Mover_Alternating
  imports Five_Reverse_Physical_Interior_Readout.Five_Reverse_Wake_Mover_Source
begin

text \<open>The following finite words are actual acquired source suffixes.  Each
scan consumes two cells of that suffix; neither equation is a return of the
whole source, and high-face clearance remains a separate obligation.\<close>

definition five_mover_even :: "nat \<Rightarrow> nat list" where
  "five_mover_even r = [3,3] @ concat (replicate r five_wake_clear_supplier) @ [2]"

definition five_mover_odd :: "nat \<Rightarrow> nat list" where
  "five_mover_odd r = [3,3] @ concat (replicate r five_wake_clear_supplier) @ [2,9,7]"

lemma five_mover_scan_even:
  "five_wake_scan 7 0 (five_mover_even (Suc r)) =
    ([7,0] @ five_mover_odd r,(0,2))"
proof -
  have first: "five_wake_scan 7 0 [3,3] = ([7,0],(3,3))"
    by (simp add: five_point_stencil_def Let_def)
  have last: "five_wake_scan 7 0 [2] = ([7],(0,2))"
    by (simp add: five_point_stencil_def Let_def)
  have inner: "five_wake_scan 3 3
      (concat (replicate (Suc r) five_wake_clear_supplier) @ [2]) =
    ([3,3] @ concat (replicate r five_wake_clear_supplier) @ [2,9,7],(0,2))"
    by (subst five_wake_scan_append)
      (simp only: five_wake_supplier_scan last Let_def fst_conv snd_conv append_assoc append.simps)
  have whole: "five_wake_scan 7 0
      ([3,3] @ (concat (replicate (Suc r) five_wake_clear_supplier) @ [2])) =
    ([7,0] @ ([3,3] @ concat (replicate r five_wake_clear_supplier) @ [2,9,7]),(0,2))"
    by (subst five_wake_scan_append) (simp only: first inner Let_def fst_conv snd_conv)
  show ?thesis using whole by (simp only: five_mover_even_def five_mover_odd_def append_assoc)
qed

lemma five_mover_scan_odd:
  "five_wake_scan 7 0 (five_mover_odd r) =
    ([7,0] @ five_mover_even r,(9,7))"
proof (cases r)
  case 0
  then show ?thesis
    by (simp add: five_mover_even_def five_mover_odd_def
      five_point_stencil_def Let_def)
next
  case (Suc s)
  have first: "five_wake_scan 7 0 [3,3] = ([7,0],(3,3))"
    by (simp add: five_point_stencil_def Let_def)
  have last: "five_wake_scan 7 0 [2,9,7] = ([7,0,2],(9,7))"
    by (simp add: five_point_stencil_def Let_def)
  have inner: "five_wake_scan 3 3
      (concat (replicate (Suc s) five_wake_clear_supplier) @ [2,9,7]) =
    ([3,3] @ concat (replicate s five_wake_clear_supplier) @ [2,9,7,0,2],(9,7))"
    by (subst five_wake_scan_append)
      (simp only: five_wake_supplier_scan last Let_def fst_conv snd_conv append_assoc append.simps)
  have supplier: "concat (replicate (Suc s) five_wake_clear_supplier) =
      concat (replicate s five_wake_clear_supplier) @ [2,9,7,0]"
    by (subst five_wake_supplier_tail) (simp only: five_wake_clear_supplier_def)
  have joined: "[3,3] @ concat (replicate s five_wake_clear_supplier) @ [2,9,7,0,2] =
      five_mover_even (Suc s)"
    by (simp only: five_mover_even_def supplier append_assoc append.simps)
  have whole: "five_wake_scan 7 0
      ([3,3] @ (concat (replicate (Suc s) five_wake_clear_supplier) @ [2,9,7])) =
    ([7,0] @ five_mover_even (Suc s),(9,7))"
    by (subst five_wake_scan_append) (simp only: first inner joined Let_def fst_conv snd_conv)
  show ?thesis using whole Suc by (simp only: five_mover_odd_def append_assoc)
qed

lemma five_mover_supplier_atom_length [simp]:
  "length five_wake_clear_supplier = 4"
  by (simp add: five_wake_clear_supplier_def)

lemma five_mover_supplier_length [simp]:
  "length (concat (replicate n five_wake_clear_supplier)) = 4*n"
  by (induction n) (simp_all add: five_wake_clear_supplier_def algebra_simps)

lemma five_mover_scan_terminal:
  "five_wake_scan 7 0 (five_mover_even 0) = ([7,0,3],(3,2))"
  by (simp add: five_mover_even_def five_point_stencil_def Let_def)

lemma five_mover_visible [simp]:
  "last ([7,0] @ five_mover_even r) \<noteq> 0"
  "last ([7,0] @ five_mover_odd r) \<noteq> 0"
  by (simp_all add: five_mover_even_def five_mover_odd_def)

inductive five_mover_residual_step :: "nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  even: "five_mover_residual_step (five_mover_even (Suc r)) (five_mover_odd r)"
| odd: "five_mover_residual_step (five_mover_odd r) (five_mover_even r)"
| terminal: "five_mover_residual_step (five_mover_even 0) [3]"

inductive five_mover_residual_steps :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  zero: "five_mover_residual_steps q 0 q"
| more: "five_mover_residual_step q q' \<Longrightarrow>
    five_mover_residual_steps q' n q'' \<Longrightarrow>
    five_mover_residual_steps q (Suc n) q''"

lemma five_mover_residual_step_length:
  assumes "five_mover_residual_step q q'"
  shows "length q' + 2 = length q" "q' \<noteq> []"
proof -
  show "length q' + 2 = length q"
    using assms by (cases rule: five_mover_residual_step.cases)
      (simp_all add: five_mover_even_def five_mover_odd_def)
  show "q' \<noteq> []"
    using assms by (cases rule: five_mover_residual_step.cases)
      (simp_all add: five_mover_even_def five_mover_odd_def)
qed

lemma five_mover_residual_scan:
  assumes "five_mover_residual_step q q'"
  shows "\<exists>a b. five_wake_scan 7 0 q = ([7,0] @ q',(a,b)) \<and> last q' \<noteq> 0"
  using assms
proof (cases rule: five_mover_residual_step.cases)
  case (even r)
  have visible: "last (five_mover_odd r) \<noteq> 0"
    by (simp add: five_mover_odd_def)
  show ?thesis using even five_mover_scan_even[of r] visible by blast
next
  case (odd r)
  have visible: "last (five_mover_even r) \<noteq> 0"
    by (simp add: five_mover_even_def)
  show ?thesis using odd five_mover_scan_odd[of r] visible by blast
next
  case terminal
  show ?thesis using terminal five_mover_scan_terminal by auto
qed

lemma five_mover_residual_steps_length:
  assumes "five_mover_residual_steps q n q'"
  shows "length q' + 2*n = length q"
  using assms
proof (induction rule: five_mover_residual_steps.induct)
  case (zero q)
  then show ?case by simp
next
  case (more q q' n q'')
  have "length q' + 2 = length q"
    by (rule five_mover_residual_step_length(1)[OF more.hyps(1)])
  with more.IH show ?case by simp
qed

corollary five_mover_even_finite_budget:
  assumes "five_mover_residual_steps (five_mover_even r) n q"
  shows "n \<le> 2*r+1"
proof -
  have length: "length q + 2*n = 4*r+3"
    using five_mover_residual_steps_length[OF assms]
    by (simp add: five_mover_even_def)
  show ?thesis using length by arith
qed

text \<open>These are physical source statements: the acquired word occurs in
w, and the final nonzero emitted cell protects the retained prefix from high
normalization. The uninspected suffix and the high-face guard remain distinct.\<close>

theorem five_mover_even_physical:
  fixes w suffix :: "nat list" and p k h m r :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @
      five_mover_even (Suc r) @ suffix"
  shows "\<exists>tail. five_point_two_word w =
    five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
    concat (replicate (Suc m) five_wake_clear_supplier) @ five_mover_odd r @ tail"
proof -
  have nonempty: "[7,0] @ five_mover_odd r \<noteq> []" by simp
  have visible: "last ([7,0] @ five_mover_odd r) \<noteq> 0"
    by (rule five_mover_visible(2))
  obtain tail where result: "five_point_two_word w =
    five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
    concat (replicate m five_wake_clear_supplier) @ [2,9] @
      ([7,0] @ five_mover_odd r) @ tail"
    using five_wake_supplier_scanned_extension[OF phase dec clear source
      five_mover_scan_even nonempty visible] by blast
  show ?thesis
    apply (rule exI[where x=tail])
    apply (subst five_wake_supplier_tail)
    using result by (simp only: five_wake_clear_supplier_def append_assoc append.simps)
qed

theorem five_mover_odd_physical:
  fixes w suffix :: "nat list" and p k h m r :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @
      five_mover_odd r @ suffix"
  shows "\<exists>tail. five_point_two_word w =
    five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
    concat (replicate (Suc m) five_wake_clear_supplier) @ five_mover_even r @ tail"
proof -
  have nonempty: "[7,0] @ five_mover_even r \<noteq> []" by simp
  have visible: "last ([7,0] @ five_mover_even r) \<noteq> 0"
    by (rule five_mover_visible(1))
  obtain tail where result: "five_point_two_word w =
    five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
    concat (replicate m five_wake_clear_supplier) @ [2,9] @
      ([7,0] @ five_mover_even r) @ tail"
    using five_wake_supplier_scanned_extension[OF phase dec clear source
      five_mover_scan_odd nonempty visible] by blast
  show ?thesis
    apply (rule exI[where x=tail])
    apply (subst five_wake_supplier_tail)
    using result by (simp only: five_wake_clear_supplier_def append_assoc append.simps)
qed

text \<open>The actual acquired residual determines both the next ordered
low prefix and the physical high face. The width condition still uses the
trim read from this same source; no later halo or repeat is assumed.\<close>

theorem five_mover_physical_ordered_faces:
  fixes w q q' suffix :: "nat list" and p k h m cap :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w"
    and canonical: "reflected_trim_high w = w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ q @ suffix"
    and step: "five_mover_residual_step q q'"
  shows "\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
        concat (replicate (Suc m) five_wake_clear_supplier) @ q' @ tail"
    "five_high_physical_face (five_point_two_word w) =
      five_high_face_step (five_high_physical_face w)"
    "(length (five_point_two_word w) \<le> cap) \<longleftrightarrow>
      int (length w) + 2 \<le> int cap + int (five_wake_trim p) +
        int (five_point_trim (reflected_padded_source (reflected_physical_word 5 w) 0)
          (reflected_padded_source (reflected_physical_word 5 w) 1))"
proof -
  obtain a b where scan: "five_wake_scan 7 0 q = ([7,0] @ q',(a,b))"
    and visible: "last q' \<noteq> 0"
    using five_mover_residual_scan[OF step] by blast
  have nonempty: "q' \<noteq> []" by (rule five_mover_residual_step_length(2)[OF step])
  have response: "five_wake_scan 7 0 q =
      ([7,0] @ concat (replicate 0 five_wake_clear_supplier) @ q',(a,b))"
    using scan by simp
  have positive: "0 < (2::nat)" by simp
  have cut: "2 \<le> 2 + five_wake_trim p" by simp
  note faces = five_wake_supplier_variable_physical_faces
    [where r=0 and j=2,
      OF phase dec canonical clear source response nonempty visible positive cut]
  show "\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
        concat (replicate (Suc m) five_wake_clear_supplier) @ q' @ tail"
    using faces(1) by simp
  show "five_high_physical_face (five_point_two_word w) =
      five_high_face_step (five_high_physical_face w)" by (rule faces(4))
  show "(length (five_point_two_word w) \<le> cap) \<longleftrightarrow>
      int (length w) + 2 \<le> int cap + int (five_wake_trim p) +
        int (five_point_trim (reflected_padded_source (reflected_physical_word 5 w) 0)
          (reflected_padded_source (reflected_physical_word 5 w) 1))"
    by (rule faces(5))
qed

ML \<open>
  val checked = @{thms five_mover_scan_even five_mover_scan_odd
    five_mover_scan_terminal five_mover_residual_scan five_mover_residual_steps_length
    five_mover_even_finite_budget five_mover_even_physical five_mover_odd_physical
    five_mover_physical_ordered_faces};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted alternating mover";
\<close>

end
