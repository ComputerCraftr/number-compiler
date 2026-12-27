theory Five_Reverse_Wake_Mover_Source
  imports Five_Reverse_Wake_Grammar_Compiler
begin

text \<open>The existing ordered mover supplies two new clear digits at
its left seam. Each physical pair consumes one finite mover block in this
conservative prefix contract; no infinite source is assumed.\<close>

definition five_wake_clear_supplier :: "nat list" where
  "five_wake_clear_supplier = [2,9,7,0]"

lemma five_wake_supplier_conjugate:
  "[2,9] @ concat (replicate n [7,0,2,9]) =
    concat (replicate n five_wake_clear_supplier) @ [2,9]"
  by (induction n) (simp_all add: five_wake_clear_supplier_def append_assoc)

lemma five_wake_supplier_scan_blocks:
  "five_wake_scan 7 0 (concat (replicate n five_wake_clear_supplier)) =
    (concat (replicate n [7,0,2,9]),(7,0))"
  by (induction n) (simp_all add: five_wake_clear_supplier_def five_wake_scan_append
    five_point_stencil_def Let_def)

lemma five_wake_supplier_scan:
  "five_wake_scan 3 3 (concat (replicate (Suc n) five_wake_clear_supplier)) =
    ([3,3] @ concat (replicate n five_wake_clear_supplier) @ [2,9],(7,0))"
proof -
  have first: "five_wake_scan 3 3 five_wake_clear_supplier = ([3,3,2,9],(7,0))"
    by (simp add: five_wake_clear_supplier_def five_point_stencil_def Let_def)
  have joined: "[3,3,2,9] @ concat (replicate n [7,0,2,9]) =
      [3,3] @ concat (replicate n five_wake_clear_supplier) @ [2,9]"
    using five_wake_supplier_conjugate[of n] by (simp add: append_assoc)
  show ?thesis
    by (simp only: replicate.simps concat.simps five_wake_scan_append first
      five_wake_supplier_scan_blocks Let_def fst_conv snd_conv joined)
qed

lemma five_wake_append_supplier:
  assumes start: "five_wake_scan 0 0 xs = (ys,(3,3))"
  shows "five_wake_scan 0 0 (xs @ concat (replicate (Suc m) five_wake_clear_supplier)) =
    (ys @ [3,3] @ concat (replicate m five_wake_clear_supplier) @ [2,9],(7,0))"
  by (simp only: five_wake_scan_append start Let_def fst_conv snd_conv five_wake_supplier_scan)

lemma five_wake_scan_prefix_digit:
  assumes "i < length xs"
  shows "fst (five_wake_scan 0 0 (xs @ ys)) ! i = fst (five_wake_scan 0 0 xs) ! i"
  using assms by (simp add: five_wake_scan_append Let_def nth_append)

theorem five_wake_supplied_physical_step:
  fixes w suffix :: "nat list" and p k h m :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ suffix"
  shows "\<exists>tail. five_point_two_word w =
    five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
      concat (replicate m five_wake_clear_supplier) @ [2] @ tail"
proof -
  let ?m = "2*h-1"
  let ?base = "five_wake_edge p @ concat (replicate k five_wake_word) @ [3,3] @ replicate ?m 3"
  let ?ret = "five_wake_edge ((p+1) mod 6) @
      concat (replicate (k + (if p=5 then 1 else 0)) five_wake_word) @ replicate ?m 3"
  let ?supply = "concat (replicate (Suc m) five_wake_clear_supplier)"
  let ?issued_input = "?base @ ?supply"
  let ?target = "five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
      concat (replicate m five_wake_clear_supplier) @ [2]"
  have count: "2*h+1 = 2+?m" using clear by arith
  have count': "2*h+1 = ?m+2" using clear by arith
  have two: "replicate 2 (3::nat) = [3,3]" by (simp add: numeral_eq_Suc)
  have split: "w = ?issued_input @ suffix"
    using source by (simp only: five_wake_issued_def count replicate_add two append_assoc)
  have shape: "?target = ?ret @ [3,3] @ concat (replicate m five_wake_clear_supplier) @ [2]"
    by (simp only: five_wake_issued_def count' replicate_add two append_assoc)
  have base_scan: "five_wake_scan 0 0 ?base =
      (replicate (five_wake_trim p) 0 @ ?ret,(3,3))"
    by (rule five_wake_finite_scan[OF phase])
  have scan: "five_wake_scan 0 0 ?issued_input =
      (replicate (five_wake_trim p) 0 @ ?target @ [9],(7,0))"
    apply (subst five_wake_append_supplier[OF base_scan])
    by (simp only: shape append_assoc append.simps)
  have lengths: "length ?issued_input = five_wake_trim p + length ?target + 1"
    using arg_cong[OF scan, where f="\<lambda>q. length (fst q)"] by simp
  have initial: "w = five_wake_issued p k h @
      (concat (replicate (Suc m) five_wake_clear_supplier) @ suffix)"
    using source by (simp only: append_assoc)
  have border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    and trim: "five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1) = five_wake_trim p"
    using five_wake_issued_border_trim[OF phase initial] by blast+
  have cells: "fringe_cell (five_point_two_word w) (int j) = ?target ! j"
    if bound: "j < length ?target" for j
  proof -
    have index: "j + five_wake_trim p < length ?issued_input" using bound lengths by arith
    have scan_digit: "fst (five_wake_scan 0 0 ?issued_input) ! (j + five_wake_trim p) = ?target ! j"
      using scan bound by (simp add: nth_append)
    have issued_input: "fst (five_wake_scan 0 0 w) ! (j + five_wake_trim p) = ?target ! j"
      unfolding split by (rule trans[OF five_wake_scan_prefix_digit[OF index] scan_digit])
    have within: "j + five_wake_trim p < length w" using index split by simp
    have raw: "five_clearance_step (fringe_cell w) (int (j + five_wake_trim p)) = ?target ! j"
      using five_wake_scan_fringe[OF within] issued_input by simp
    show ?thesis using fringe_two_word[OF dec border trim[symmetric], of "int j"] raw
      by (simp add: five_clearance_step_def algebra_simps)
  qed
  have nonempty: "?target \<noteq> []" and last: "last ?target \<noteq> 0" by simp_all
  obtain tail where "five_point_two_word w = ?target @ tail"
    using five_wake_prefix_from_fringe[OF nonempty last cells] by blast
  then show ?thesis by (auto simp only: append_assoc)
qed

text \<open>The scan carries both ordered seam cells into the actual retained
suffix. A nonzero final output digit keeps the whole prefix visible through
physical high-zero normalization.\<close>

lemma five_wake_scanned_physical_prefix:
  fixes w input suffix target :: "nat list" and p a b :: nat
  assumes dec: "reflected_decimal w"
    and border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    and trim: "five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1) = five_wake_trim p"
    and source: "w = input @ suffix"
    and scan: "five_wake_scan 0 0 input = (replicate (five_wake_trim p) 0 @ target,(a,b))"
    and nonempty: "target \<noteq> []" and final: "last target \<noteq> 0"
  shows "\<exists>tail. five_point_two_word w = target @ tail"
proof -
  have lengths: "length input = five_wake_trim p + length target"
    using arg_cong[OF scan, where f="\<lambda>q. length (fst q)"] by simp
  have cells: "fringe_cell (five_point_two_word w) (int j) = target ! j"
    if bound: "j < length target" for j
  proof -
    have index: "j + five_wake_trim p < length input" using bound lengths by arith
    have scan_digit: "fst (five_wake_scan 0 0 input) ! (j + five_wake_trim p) = target ! j"
      using scan bound by (simp add: nth_append)
    have issued_input: "fst (five_wake_scan 0 0 w) ! (j + five_wake_trim p) = target ! j"
      unfolding source by (rule trans[OF five_wake_scan_prefix_digit[OF index] scan_digit])
    have within: "j + five_wake_trim p < length w" using index source by simp
    have raw: "five_clearance_step (fringe_cell w) (int (j + five_wake_trim p)) = target ! j"
      using five_wake_scan_fringe[OF within] issued_input by simp
    show ?thesis using fringe_two_word[OF dec border trim[symmetric], of "int j"] raw
      by (simp add: five_clearance_step_def algebra_simps)
  qed
  show ?thesis by (rule five_wake_prefix_from_fringe[OF nonempty final cells])
qed

text \<open>At the physical seam the supplier ends with ordered cells (7,0).
The actual next source cells (2,0,2) emit (7,0,5); together with the
already emitted 2,9 they provide one new whole supplier block. The final 5
is an explicit witness against losing that block during normalization.\<close>

theorem five_wake_supplier_scanned_extension:
  fixes w suffix extra out :: "nat list" and p k h m a b :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ extra @ suffix"
    and response: "five_wake_scan 7 0 extra = (out,(a,b))"
    and visible: "out \<noteq> []" "last out \<noteq> 0"
  shows "\<exists>tail. five_point_two_word w =
    five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
      concat (replicate m five_wake_clear_supplier) @ [2,9] @ out @ tail"
proof -
  let ?r = "2*h-1"
  let ?base = "five_wake_edge p @ concat (replicate k five_wake_word) @ [3,3] @ replicate ?r 3"
  let ?ret = "five_wake_edge ((p+1) mod 6) @
      concat (replicate (k + (if p=5 then 1 else 0)) five_wake_word) @ replicate ?r 3"
  let ?supply = "concat (replicate (Suc m) five_wake_clear_supplier)"
  let ?input = "(?base @ ?supply) @ extra"
  let ?target = "five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
      concat (replicate m five_wake_clear_supplier) @ [2,9] @ out"
  have count: "2*h+1 = 2+?r" using clear by arith
  have count': "2*h+1 = ?r+2" using clear by arith
  have two: "replicate 2 (3::nat) = [3,3]" by (simp add: numeral_eq_Suc)
  have split: "w = ?input @ suffix"
    using source by (simp only: five_wake_issued_def count replicate_add two append_assoc)
  have shape: "?target = ?ret @ [3,3] @ concat (replicate m five_wake_clear_supplier) @ [2,9] @ out"
    by (simp only: five_wake_issued_def count' replicate_add two append_assoc)
  have base_scan: "five_wake_scan 0 0 ?base = (replicate (five_wake_trim p) 0 @ ?ret,(3,3))"
    by (rule five_wake_finite_scan[OF phase])
  have supplied: "five_wake_scan 0 0 (?base @ ?supply) =
      (replicate (five_wake_trim p) 0 @ ?ret @ [3,3] @
        concat (replicate m five_wake_clear_supplier) @ [2,9],(7,0))"
    using five_wake_append_supplier[OF base_scan, where m=m] by simp
  have scan: "five_wake_scan 0 0 ?input =
      (replicate (five_wake_trim p) 0 @ ?target,(a,b))"
    apply (subst five_wake_scan_append[where a=0 and b=0 and xs="?base @ ?supply" and ys=extra])
    apply (simp only: supplied response Let_def fst_conv snd_conv shape)
    by (simp only: append_assoc)
  have initial: "w = five_wake_issued p k h @
      (concat (replicate (Suc m) five_wake_clear_supplier) @ extra @ suffix)"
    using source by (simp only: append_assoc)
  have border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    and trim: "five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1) = five_wake_trim p"
    using five_wake_issued_border_trim[OF phase initial] by blast+
  have nonempty: "?target \<noteq> []" and final: "last ?target \<noteq> 0" using visible by simp_all
  show ?thesis
    using five_wake_scanned_physical_prefix[OF dec border trim split scan nonempty final] by (simp only: append_assoc)
qed

lemma five_wake_supplier_tail: "concat (replicate (Suc m) five_wake_clear_supplier) =
      concat (replicate m five_wake_clear_supplier) @ five_wake_clear_supplier"
    by (induction m) (simp_all add: append_assoc)

text \<open>The first two source cells after a supplier enter through the
actual ordered seam (7,0). Both equations are necessary and sufficient for
the scan to emit the two missing cells (7,0). A later nonzero scanned cell
is separately required to retain the final zero after normalization.\<close>

lemma five_wake_supplier_suffix_guard:
  "take 2 (fst (five_wake_scan 7 0 (a#b#suffix))) = [7,0] \<longleftrightarrow>
    five_point_stencil 7 0 a = 7 \<and> five_point_stencil 0 a b = 0"
  by (simp add: Let_def numeral_eq_Suc)

theorem five_wake_supplier_reissue_visible:
  fixes w suffix extra more :: "nat list" and p k h m a b :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ extra @ suffix"
    and response: "five_wake_scan 7 0 extra = ([7,0] @ more,(a,b))"
    and visible: "more \<noteq> []" "last more \<noteq> 0"
  shows "\<exists>tail. five_point_two_word w =
    five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ more @ tail"
proof -
  have output_visible: "([7,0] @ more) \<noteq> []" "last ([7,0] @ more) \<noteq> 0"
    using visible by simp_all
  show ?thesis
    using five_wake_supplier_scanned_extension[OF phase dec clear source response output_visible]
    apply (simp only: five_wake_supplier_tail append_assoc)
    by (simp only: five_wake_clear_supplier_def append.simps)
qed

text \<open>The ordered suffix scan may expose more than one supplier.
Every additional full supplier is paid for by four actual suffix cells;
the visible residual preserves the final zero under normalization. The
identity below counts the scanned local source and makes no claim that the
unseen remainder or either physical face repeats.\<close>

theorem five_wake_supplier_variable_count:
  fixes w suffix extra more :: "nat list" and p k h m r a b :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ extra @ suffix"
    and response: "five_wake_scan 7 0 extra =
      ([7,0] @ concat (replicate r five_wake_clear_supplier) @ more,(a,b))"
    and visible: "more \<noteq> []" "last more \<noteq> 0"
  shows "\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
        concat (replicate (Suc (m+r)) five_wake_clear_supplier) @ more @ tail"
    "length extra = 2 + 4*r + length more"
    "4 * Suc m + length extra = 4 * Suc (m+r) + length more + 2"
proof -
  let ?out = "[7,0] @ concat (replicate r five_wake_clear_supplier) @ more"
  have output_visible: "?out \<noteq> []" "last ?out \<noteq> 0" using visible by simp_all
  have count: "Suc (m+r) = m + Suc r" by arith
  have supplied_blocks: "concat (replicate (Suc (m+r)) five_wake_clear_supplier) =
      concat (replicate m five_wake_clear_supplier) @ five_wake_clear_supplier @
        concat (replicate r five_wake_clear_supplier)"
    by (simp only: count replicate_add concat_append replicate.simps concat.simps append_assoc)
  show "\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
        concat (replicate (Suc (m+r)) five_wake_clear_supplier) @ more @ tail"
    using five_wake_supplier_scanned_extension[OF phase dec clear source response output_visible]
    by (subst supplied_blocks, simp only: five_wake_clear_supplier_def append_assoc append.simps)
  have supply_length: "length (concat (replicate r five_wake_clear_supplier)) = 4*r"
    by (induction r) (simp_all add: five_wake_clear_supplier_def)
  have length_scan: "length extra = length ?out"
    using arg_cong[OF response, where f="\<lambda>result. length (fst result)"] by simp
  have extra_length: "length extra = 2 + 4*r + length more"
    using length_scan by (simp add: supply_length)
  show "length extra = 2 + 4*r + length more" by (rule extra_length)
  show "4 * Suc m + length extra = 4 * Suc (m+r) + length more + 2"
    using extra_length by arith
qed

text \<open>Reissued low supply does not by itself authenticate a high-face
return. This joins the actual low and high physical ordered actions and
states the exact width-cap condition for the same source and clock.\<close>

theorem five_wake_supplier_variable_physical_faces:
  fixes w suffix extra more :: "nat list" and p k h m r a b j cap :: nat and x :: int
  assumes phase: "p < 6" and dec: "reflected_decimal w"
    and canonical: "reflected_trim_high w = w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ extra @ suffix"
    and response: "five_wake_scan 7 0 extra =
      ([7,0] @ concat (replicate r five_wake_clear_supplier) @ more,(a,b))"
    and visible: "more \<noteq> []" "last more \<noteq> 0"
    and positive: "0 < j" and cut: "2 \<le> j + five_wake_trim p"
  shows "\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
        concat (replicate (Suc (m+r)) five_wake_clear_supplier) @ more @ tail"
    "reflected_padded_source (five_point_two_word w) j =
      5 * (five_stage_digit (reflected_padded_source w (j+five_wake_trim p-1))
        (reflected_padded_source w (j+five_wake_trim p)) mod 2) +
      five_stage_digit (reflected_padded_source w (j+five_wake_trim p-2))
        (reflected_padded_source w (j+five_wake_trim p-1)) div 2"
    "fringe_cell (reflected_physical_word 5 w) x =
      5*(fringe_cell w (int (length w)-1-x) mod 2) +
        fringe_cell w (int (length w)-x) div 2"
    "five_high_physical_face (five_point_two_word w) =
      five_high_face_step (five_high_physical_face w)"
    "(length (five_point_two_word w) \<le> cap) \<longleftrightarrow>
      int (length w) + 2 \<le> int cap + int (five_wake_trim p) +
        int (five_point_trim (reflected_padded_source (reflected_physical_word 5 w) 0)
          (reflected_padded_source (reflected_physical_word 5 w) 1))"
    "length extra = 2 + 4*r + length more"
proof -
  note issued_supply = five_wake_supplier_variable_count[OF phase dec clear source response visible]
  have issued: "w = five_wake_issued p k h @
      (concat (replicate (Suc m) five_wake_clear_supplier) @ extra @ suffix)"
    using source by (simp only: append_assoc)
  have time: "0 < h" using clear by arith
  have pmod: "p mod 6 = p" using phase by simp
  have legal: "2 \<le> j + five_wake_trim ((p+0) mod 6)" using cut by (simp only: add_0_right pmod)
  note faces = five_wake_physical_ordered_faces
    [where p=p and k=k and T=h and w=w and t=0 and j=j,
      OF phase dec canonical issued time positive legal]
  show "\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
        concat (replicate (Suc (m+r)) five_wake_clear_supplier) @ more @ tail"
    by (rule issued_supply(1))
  show "reflected_padded_source (five_point_two_word w) j =
      5 * (five_stage_digit (reflected_padded_source w (j+five_wake_trim p-1))
        (reflected_padded_source w (j+five_wake_trim p)) mod 2) +
      five_stage_digit (reflected_padded_source w (j+five_wake_trim p-2))
        (reflected_padded_source w (j+five_wake_trim p-1)) div 2"
    using faces(3) by (simp only: funpow.simps id_apply add_0_right pmod)
  show "fringe_cell (reflected_physical_word 5 w) x =
      5*(fringe_cell w (int (length w)-1-x) mod 2) +
        fringe_cell w (int (length w)-x) div 2"
    using faces(4)[where x=x] by (simp only: funpow.simps id_apply)
  have border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    using faces(1) by (simp only: funpow.simps id_apply)
  show "five_high_physical_face (five_point_two_word w) =
      five_high_face_step (five_high_physical_face w)"
    by (rule five_high_face_step_physical[OF dec canonical border])
  have width: "int (length (five_point_two_word w)) = int (length w) + 2 -
      int (five_wake_trim p) - int (five_point_trim
        (reflected_padded_source (reflected_physical_word 5 w) 0)
        (reflected_padded_source (reflected_physical_word 5 w) 1))"
    using faces(5) by (simp only: funpow.simps id_apply add_0_right pmod)
  have cap_equiv: "(length (five_point_two_word w) \<le> cap) \<longleftrightarrow>
      (int (length (five_point_two_word w)) \<le> int cap)" by simp
  show "(length (five_point_two_word w) \<le> cap) \<longleftrightarrow>
      int (length w) + 2 \<le> int cap + int (five_wake_trim p) +
        int (five_point_trim (reflected_padded_source (reflected_physical_word 5 w) 0)
          (reflected_padded_source (reflected_physical_word 5 w) 1))"
    using cap_equiv width by linarith
  show "length extra = 2 + 4*r + length more" by (rule issued_supply(2))
qed

text \<open>An unrefilled handoff is authorized only when the next acquired
ordered suffix is a prefix of the preceding issued residual. A mismatch
requires separately authenticated source cells; it does not say where those
cells originate. The scan and handoff lengths give an exact finite account.\<close>

definition five_wake_retained_handoff :: "nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "five_wake_retained_handoff prior following \<longleftrightarrow> (\<exists>unread. prior = following @ unread)"

theorem five_wake_retained_scan_conservation:
  fixes extra more :: "nat \<Rightarrow> nat list" and gain a b :: "nat \<Rightarrow> nat" and n :: nat
  assumes response: "\<And>i. i < n \<Longrightarrow> five_wake_scan 7 0 (extra i) =
      ([7,0] @ concat (replicate (gain i) five_wake_clear_supplier) @ more i,(a i,b i))"
    and handoff: "\<And>i. Suc i < n \<Longrightarrow> five_wake_retained_handoff (more i) (extra (Suc i))"
  shows "2*n + 4*(\<Sum>i<n. gain i) +
      (\<Sum>i<n-1. length (more i) - length (extra (Suc i))) +
      (if n=0 then length (extra 0) else length (more (n-1))) = length (extra 0)"
proof -
  have supplier_length: "length (concat (replicate r five_wake_clear_supplier)) = 4*r" for r
    by (induction r) (simp_all add: five_wake_clear_supplier_def)
  have local_length: "length (extra i) = 2 + 4*gain i + length (more i)" if "i < n" for i
  proof -
    have "length (extra i) = length ([7,0] @ concat (replicate (gain i) five_wake_clear_supplier) @ more i)"
      using arg_cong[OF response[OF that], where f="\<lambda>result. length (fst result)"] by simp
    then show ?thesis by (simp add: supplier_length)
  qed
  let ?gap = "\<lambda>i. length (more i) - length (extra (Suc i))"
  have invariant: "2*i + 4*(\<Sum>j<i. gain j) + (\<Sum>j<i-1. ?gap j) +
      (if i=0 then length (extra 0) else length (more (i-1))) = length (extra 0)"
    if "i \<le> n" for i
    using that
  proof (induction i)
    case 0
    show ?case by simp
  next
    case (Suc i)
    have bound: "i \<le> n" and active: "i < n" using Suc.prems by arith+
    note prior = Suc.IH[OF bound]
    note step = local_length[OF active]
    show ?case
    proof (cases "i=0")
      case True
      then show ?thesis using step by simp
    next
      case False
      have prior_exact: "2*i + 4*(\<Sum>j<i. gain j) + (\<Sum>j<i-1. ?gap j) +
          length (more (i-1)) = length (extra 0)"
        using prior False by simp
      have previous: "Suc (i-1) = i" using False by arith
      have link_bound: "Suc (i-1) < n" using active previous by simp
      have link: "five_wake_retained_handoff (more (i-1)) (extra i)"
        using handoff[OF link_bound] by (simp only: previous)
      obtain unread where retained: "more (i-1) = extra i @ unread"
        using link unfolding five_wake_retained_handoff_def by blast
      have split_length: "length (more (i-1)) = length (extra i) + ?gap (i-1)"
        using retained by (simp only: previous retained length_append; arith)
      have gap_step: "(\<Sum>j<i. ?gap j) = (\<Sum>j<i-1. ?gap j) + ?gap (i-1)"
      proof -
        have "(\<Sum>j<Suc (i-1). ?gap j) = (\<Sum>j<i-1. ?gap j) + ?gap (i-1)"
          by (simp only: sum.lessThan_Suc)
        then show ?thesis by (simp only: previous)
      qed
      have carried: "length (more (i-1)) = 2 + 4*gain i + length (more i) + ?gap (i-1)"
        by (subst split_length, subst step) (rule refl)
      have prior_total: "2*i + 4*(\<Sum>j<i. gain j) + (\<Sum>j<i-1. ?gap j) +
          (2 + 4*gain i + length (more i) + ?gap (i-1)) = length (extra 0)"
        by (subst carried[symmetric], rule prior_exact)
      have prev_index: "Suc i - 1 = i" by simp
      show ?thesis
        apply (rule trans[OF _ prior_total])
        by (simp only: Suc_not_Zero if_False prev_index sum.lessThan_Suc gap_step
              mult_Suc_right distrib_left add_ac)
    qed
  qed
  show ?thesis by (rule invariant) simp
qed

corollary five_wake_retained_scan_bound:
  fixes extra more :: "nat \<Rightarrow> nat list" and gain a b :: "nat \<Rightarrow> nat" and n :: nat
  assumes response: "\<And>i. i < n \<Longrightarrow> five_wake_scan 7 0 (extra i) =
      ([7,0] @ concat (replicate (gain i) five_wake_clear_supplier) @ more i,(a i,b i))"
    and handoff: "\<And>i. Suc i < n \<Longrightarrow> five_wake_retained_handoff (more i) (extra (Suc i))"
  shows "2*n + 4*(\<Sum>i<n. gain i) \<le> length (extra 0)"
  using five_wake_retained_scan_conservation[where extra=extra and more=more and n=n and gain=gain and a=a and b=b, OF response handoff] by arith

text \<open>Each scan may separately be tied to its actual physical source.
No closure of the source sequence or its high face is assumed.\<close>

theorem five_wake_retained_physical_step:
  fixes w :: "nat list" and extra more suffix :: "nat \<Rightarrow> nat list"
    and gain a b blocks :: "nat \<Rightarrow> nat" and p k h i n :: nat
  assumes dec: "reflected_decimal w" and clear: "1 \<le> h" and active: "i < n"
    and source: "(five_point_two_word ^^ i) w =
      five_wake_issued ((p+i) mod 6) (k+(p+i) div 6) h @
        concat (replicate (Suc (blocks i)) five_wake_clear_supplier) @ extra i @ suffix i"
    and response: "five_wake_scan 7 0 (extra i) =
      ([7,0] @ concat (replicate (gain i) five_wake_clear_supplier) @ more i,(a i,b i))"
    and visible: "more i \<noteq> []" "last (more i) \<noteq> 0"
  shows "\<exists>tail. (five_point_two_word ^^ Suc i) w =
      five_wake_issued ((p+Suc i) mod 6) (k+(p+Suc i) div 6) h @
        concat (replicate (Suc (blocks i + gain i)) five_wake_clear_supplier) @ more i @ tail"
proof -
  have phase: "(p+i) mod 6 < 6" by simp
  have decimal: "reflected_decimal ((five_point_two_word ^^ i) w)"
    by (rule five_wake_iterated_pair_decimal[OF dec])
  note action = five_wake_supplier_variable_count(1)[OF phase decimal clear source response visible]
  have phase_step: "(((p+i) mod 6)+1) mod 6 = (p+Suc i) mod 6" by presburger
  have block_step: "(p+i) div 6 + (if (p+i) mod 6=5 then 1 else 0) = (p+Suc i) div 6"
    by presburger
  show ?thesis using action
    by (simp only: funpow.simps comp_apply phase_step block_step add.assoc)
qed

corollary five_wake_unissued_suffix_required:
  fixes extra more :: "nat \<Rightarrow> nat list" and gain a b :: "nat \<Rightarrow> nat" and n :: nat
  assumes response: "\<And>i. i < n \<Longrightarrow> five_wake_scan 7 0 (extra i) =
      ([7,0] @ concat (replicate (gain i) five_wake_clear_supplier) @ more i,(a i,b i))"
    and exceeds: "length (extra 0) < 2*n + 4*(\<Sum>i<n. gain i)"
  shows "\<exists>i. Suc i < n \<and> \<not> five_wake_retained_handoff (more i) (extra (Suc i))"
proof (rule ccontr)
  assume none: "\<not> (\<exists>i. Suc i < n \<and> \<not> five_wake_retained_handoff (more i) (extra (Suc i)))"
  have handoff: "five_wake_retained_handoff (more i) (extra (Suc i))" if "Suc i < n" for i
    using none that by blast
  have "2*n + 4*(\<Sum>i<n. gain i) \<le> length (extra 0)"
    by (rule five_wake_retained_scan_bound[where extra=extra and more=more and n=n and gain=gain and a=a and b=b, OF response handoff])
  then show False using exceeds by arith
qed

text \<open>The following is a finite guarded induction, not autonomous
replenishment: at every requested pair the actual physical suffix must issue
a visible ordered scan. The condition can fail even after a valid reissue.\<close>

theorem five_wake_supplier_guarded_reissues:
  fixes w suffix :: "nat list" and p k h m n :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ suffix"
    and guard: "\<And>i tail. i < n \<Longrightarrow>
      (five_point_two_word ^^ i) w =
        five_wake_issued ((p+i) mod 6) (k+(p+i) div 6) h @
          concat (replicate (Suc m) five_wake_clear_supplier) @ tail \<Longrightarrow>
      \<exists>extra rest more a b. tail = extra @ rest \<and>
        five_wake_scan 7 0 extra = ([7,0] @ more,(a,b)) \<and>
        more \<noteq> [] \<and> last more \<noteq> 0"
  shows "\<exists>tail. (five_point_two_word ^^ n) w =
    five_wake_issued ((p+n) mod 6) (k+(p+n) div 6) h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ tail"
proof -
  have all: "\<And>i. i \<le> n \<Longrightarrow> \<exists>tail. (five_point_two_word ^^ i) w =
      five_wake_issued ((p+i) mod 6) (k+(p+i) div 6) h @
        concat (replicate (Suc m) five_wake_clear_supplier) @ tail"
  proof -
    fix i
    assume "i \<le> n"
    then show "\<exists>tail. (five_point_two_word ^^ i) w =
      five_wake_issued ((p+i) mod 6) (k+(p+i) div 6) h @
        concat (replicate (Suc m) five_wake_clear_supplier) @ tail"
    proof (induction i)
      case 0
      show ?case using source phase by simp
    next
      case (Suc i)
      have previous_bound: "i \<le> n" and active: "i < n" using Suc.prems by arith+
      obtain tail where current: "(five_point_two_word ^^ i) w =
        five_wake_issued ((p+i) mod 6) (k+(p+i) div 6) h @
          concat (replicate (Suc m) five_wake_clear_supplier) @ tail"
        using Suc.IH[OF previous_bound] by blast
      obtain extra rest more a b where split: "tail = extra @ rest"
        and response: "five_wake_scan 7 0 extra = ([7,0] @ more,(a,b))"
        and visible: "more \<noteq> []" "last more \<noteq> 0"
        using guard[OF active current] by blast
      have physical: "(five_point_two_word ^^ i) w =
        five_wake_issued ((p+i) mod 6) (k+(p+i) div 6) h @
          concat (replicate (Suc m) five_wake_clear_supplier) @ extra @ rest"
        using current split by (simp only: append_assoc)
      have pbound: "(p+i) mod 6 < 6" by simp
      have decimal: "reflected_decimal ((five_point_two_word ^^ i) w)"
        by (rule five_wake_iterated_pair_decimal[OF dec])
      obtain out where emitted: "five_point_two_word ((five_point_two_word ^^ i) w) =
        five_wake_issued ((((p+i) mod 6)+1) mod 6)
          (k+(p+i) div 6 + (if (p+i) mod 6=5 then 1 else 0)) h @
          concat (replicate (Suc m) five_wake_clear_supplier) @ more @ out"
        using five_wake_supplier_reissue_visible[OF pbound decimal clear physical response visible] by blast
      have phase_step: "(((p+i) mod 6)+1) mod 6 = (p+Suc i) mod 6" by presburger
      have block_step: "(p+i) div 6 + (if (p+i) mod 6=5 then 1 else 0) = (p+Suc i) div 6"
        by presburger
      show ?case by (rule exI[of _ "more @ out"]) (use emitted in
        \<open>simp only: funpow.simps comp_apply phase_step block_step add.assoc append_assoc\<close>)
    qed
  qed
  show ?thesis by (rule all) simp
qed

theorem five_wake_supplier_reissue_202:
  fixes w suffix :: "nat list" and p k h m :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ [2,0,2] @ suffix"
  shows "\<exists>tail. five_point_two_word w =
    five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ [5] @ tail"
proof -
  have response: "five_wake_scan 7 0 [2,0,2] = ([7,0,5],(0,2))"
    by (simp add: five_point_stencil_def Let_def)
  have ext: "five_wake_scan 7 0 [2,0,2] = ([7,0] @ [5],(0,2))" using response by simp
  show ?thesis by (rule five_wake_supplier_reissue_visible[OF phase dec clear source ext]) simp_all
qed

text \<open>After the preceding reissue, the new retained suffix begins with
5. With the actual incoming seam (7,0), its first scanned digit is 2,
not the 7 needed by another supplier block. This is an obstruction to
immediately reissuing the same block count, not a claim about later phases.\<close>

theorem five_wake_supplier_suffix_5_obstruction:
  fixes w suffix :: "nat list" and p k h m :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ [5] @ suffix"
  shows "\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
        concat (replicate m five_wake_clear_supplier) @ [2,9,2] @ tail"
    "\<not> (\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
        concat (replicate (Suc m) five_wake_clear_supplier) @ tail)"
proof -
  let ?prefix = "five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
      concat (replicate m five_wake_clear_supplier)"
  have response: "five_wake_scan 7 0 [5] = ([2],(0,5))"
    by (simp add: five_point_stencil_def Let_def)
  have visible: "([2]::nat list) \<noteq> []" "last ([2]::nat list) \<noteq> 0" by simp_all
  obtain tail where emitted: "five_point_two_word w = ?prefix @ [2,9,2] @ tail"
    using five_wake_supplier_scanned_extension[OF phase dec clear source response visible]
    by (auto simp only: append_assoc append.simps)
  show "\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
        concat (replicate m five_wake_clear_supplier) @ [2,9,2] @ tail"
    by (rule exI[of _ tail]) (use emitted in \<open>simp only: append_assoc\<close>)
  show "\<not> (\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
        concat (replicate (Suc m) five_wake_clear_supplier) @ tail)"
  proof
    assume "\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
        concat (replicate (Suc m) five_wake_clear_supplier) @ tail"
    then obtain other where other: "five_point_two_word w =
      ?prefix @ five_wake_clear_supplier @ other"
      by (auto simp only: five_wake_supplier_tail append_assoc)
    have "[2,9,2] @ tail = five_wake_clear_supplier @ other"
      using trans[OF emitted[symmetric] other] by (simp only: append_assoc same_append_eq)
    then show False by (simp add: five_wake_clear_supplier_def)
  qed
qed

text \<open>Repeated supply is bounded by the actual number of mover
blocks. The physical clear-run budget is unchanged at each funded pair.\<close>

theorem five_wake_supplied_physical_horizon:
  fixes w suffix :: "nat list" and p k h m n :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate m five_wake_clear_supplier) @ suffix"
    and clock_bound: "n \<le> m"
  shows "\<exists>tail. (five_point_two_word ^^ n) w =
    five_wake_issued ((p+n) mod 6) (k+(p+n) div 6) h @
      concat (replicate (m-n) five_wake_clear_supplier) @ tail"
  using clock_bound
proof (induction n)
  case 0
  show ?case using source phase by simp
next
  case (Suc n)
  have earlier_bound: "n \<le> m" and remaining: "m-n = Suc (m-Suc n)"
    using Suc.prems by arith+
  obtain tail where prior: "(five_point_two_word ^^ n) w =
    five_wake_issued ((p+n) mod 6) (k+(p+n) div 6) h @
      concat (replicate (m-n) five_wake_clear_supplier) @ tail"
    using Suc.IH[OF earlier_bound] by blast
  have current: "(five_point_two_word ^^ n) w =
    five_wake_issued ((p+n) mod 6) (k+(p+n) div 6) h @
      concat (replicate (Suc (m-Suc n)) five_wake_clear_supplier) @ tail"
    using prior by (simp only: remaining)
  have pbound: "(p+n) mod 6 < 6" by simp
  have decimal: "reflected_decimal ((five_point_two_word ^^ n) w)"
    by (rule five_wake_iterated_pair_decimal[OF dec])
  obtain tail' where next_source: "five_point_two_word ((five_point_two_word ^^ n) w) =
    five_wake_issued ((((p+n) mod 6)+1) mod 6)
      (k+(p+n) div 6 + (if (p+n) mod 6=5 then 1 else 0)) h @
      concat (replicate (m-Suc n) five_wake_clear_supplier) @ [2] @ tail'"
    using five_wake_supplied_physical_step[OF pbound decimal clear current] by blast
  have phase_step: "(((p+n) mod 6)+1) mod 6 = (p+Suc n) mod 6" by presburger
  have block_step: "(p+n) div 6 + (if (p+n) mod 6=5 then 1 else 0) = (p+Suc n) div 6"
    by presburger
  show ?case by (rule exI[of _ "[2] @ tail'"]) (use next_source in
    \<open>simp only: funpow.simps comp_apply phase_step block_step add.assoc append_assoc\<close>)
qed

text \<open>A physical high face remains an image after each ordered pair.
Its finite dependency cone therefore does not depend on how the low wake
obtained its clearance. The separate supplied-wake theorem provides the
actual low source and its finite clock.\<close>

theorem five_wake_image_grammar_tight_cone:
  fixes w :: "nat list" and n d :: nat and j :: int and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and image: "five_point_image (decimal_lsd_value w)"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and size: "2 \<le> d"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (d+2*n) \<Longrightarrow>
      five_high_physical_face w x = G x"
    and low: "0 \<le> j" and high: "j < int d"
  shows "five_high_physical_face ((five_point_two_word ^^ n) w) j =
    (five_wake_grammar_step ^^ n) G j"
  using size initial low high
proof (induction n arbitrary: d j)
  case 0
  have equal: "five_high_physical_face w j = G j"
    by (rule "0.prems"(2)) (use "0.prems"(3,4) in simp_all)
  show ?case using equal by simp
next
  case (Suc n)
  have larger: "2 \<le> d+2" using Suc.prems(1) by arith
  have window: "five_high_physical_face ((five_point_two_word ^^ n) w) x =
      (five_wake_grammar_step ^^ n) G x"
    if "-2 \<le> x" "x \<le> int d+1" for x :: int
  proof (cases "x < 0")
    case True
    have zero: "(five_wake_grammar_step ^^ n) G x = 0"
      by (rule five_wake_grammar_negative[OF exterior True])
    show ?thesis using True zero by (simp add: five_high_physical_face_def fringe_cell_def)
  next
    case False
    have nonnegative: "0 \<le> x" using False by arith
    have fit: "x < int (d+2)" using that(2) by simp
    have prefix: "five_high_physical_face w y = G y"
      if "0 \<le> y" "y < int ((d+2)+2*n)" for y :: int
    proof -
      have limit: "y < int (d+2*Suc n)" using that(2) by (simp add: algebra_simps)
      show ?thesis by (rule Suc.prems(2)[OF that(1) limit])
    qed
    show ?thesis by (rule Suc.IH[OF larger prefix nonnegative fit])
  qed
  have step: "five_high_face_step (five_high_physical_face ((five_point_two_word ^^ n) w)) j =
      five_high_face_step ((five_wake_grammar_step ^^ n) G) j"
  proof (rule five_high_ordered_demand_congruence(2)
      [where H="five_high_physical_face ((five_point_two_word ^^ n) w)"
        and K="(five_wake_grammar_step ^^ n) G" and m=d and j=j])
    show "2 \<le> d" by (rule Suc.prems(1))
  next
    fix x assume "-2 \<le> x" "x \<le> int d+1"
    show "five_high_physical_face ((five_point_two_word ^^ n) w) x =
        (five_wake_grammar_step ^^ n) G x" by (rule window[OF \<open>-2 \<le> x\<close> \<open>x \<le> int d+1\<close>])
  next
    show "0 \<le> j" by (rule Suc.prems(3))
  next
    show "j < int d" by (rule Suc.prems(4))
  qed
  note current = five_high_face_iterate_physical[OF dec canonical image, where n=n]
  note following = five_high_face_iterate_physical[OF dec canonical image, where n="Suc n"]
  have physical_next: "five_high_physical_face ((five_point_two_word ^^ Suc n) w) j =
      five_high_face_step (five_high_physical_face ((five_point_two_word ^^ n) w)) j"
    using current following by (simp only: funpow.simps comp_apply)
  have outer: "five_wake_grammar_step ((five_wake_grammar_step ^^ n) G) j =
      five_high_face_step ((five_wake_grammar_step ^^ n) G) j"
    using Suc.prems(3) by (simp only: five_wake_grammar_step_def; simp)
  have grammar_next: "(five_wake_grammar_step ^^ Suc n) G j =
      five_high_face_step ((five_wake_grammar_step ^^ n) G) j"
    using outer by (simp only: funpow.simps comp_apply)
  show ?case using physical_next step grammar_next by simp
qed

corollary five_wake_supplied_cyclic_ordered_faces:
  fixes w suffix :: "nat list" and k h m n d :: nat and j :: int and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and clear: "1 \<le> h"
    and source: "w = five_wake_issued 0 k h @ concat (replicate m five_wake_clear_supplier) @ suffix"
    and funded: "n+6 \<le> m" and size: "4 \<le> d"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (d+2*(n+6)) \<Longrightarrow>
      five_high_physical_face w x = G x"
    and returns: "(five_wake_grammar_step ^^ 6) G = G"
    and low: "0 \<le> j" and high: "j < int d"
  shows "five_high_physical_face ((five_point_two_word ^^ n) w) j =
      five_high_physical_face ((five_point_two_word ^^ (n+6)) w) j"
    "reflected_padded_source ((five_point_two_word ^^ n) w) 0 =
      reflected_padded_source ((five_point_two_word ^^ (n+6)) w) 0"
    "reflected_padded_source ((five_point_two_word ^^ n) w) 1 =
      reflected_padded_source ((five_point_two_word ^^ (n+6)) w) 1"
    "\<exists>tail. (five_point_two_word ^^ (n+6)) w =
      five_wake_issued ((n+6) mod 6) (k+(n+6) div 6) h @
        concat (replicate (m-(n+6)) five_wake_clear_supplier) @ tail"
proof -
  have original: "w = five_wake_issued 0 k h @
      (concat (replicate m five_wake_clear_supplier) @ suffix)"
    using source by (simp only: append_assoc)
  have zero: "(0::nat) < 6" by simp
  have border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    using five_wake_issued_border_trim[OF zero original] by blast
  have image: "five_point_image (decimal_lsd_value w)" by (rule five_wake_border_image[OF dec border])
  have active: "n \<le> m" using funded by arith
  note earlier_bound = five_wake_supplied_physical_horizon[OF zero dec clear source active]
  note after = five_wake_supplied_physical_horizon[OF zero dec clear source funded]
  have size': "2 \<le> d" using size by arith
  have prefix: "five_high_physical_face w x = G x"
    if "0 \<le> x" "x < int (d+2*n)" for x
  proof -
    have bound: "d+2*n \<le> d+2*(n+6)" by simp
    have cast_bound: "int (d+2*n) \<le> int (d+2*(n+6))" using bound by simp
    have limit: "x < int (d+2*(n+6))" using that(2) cast_bound by linarith
    show ?thesis by (rule initial[OF that(1) limit])
  qed
  note first = five_wake_image_grammar_tight_cone
    [where w=w and n=n and d=d and j=j and G=G,
      OF dec canonical image exterior size' prefix low high]
  note second = five_wake_image_grammar_tight_cone
    [where w=w and n="n+6" and d=d and j=j and G=G,
      OF dec canonical image exterior size' initial low high]
  have periodic: "(five_wake_grammar_step ^^ (n+6)) G = (five_wake_grammar_step ^^ n) G"
    using returns by (simp only: funpow_add comp_apply)
  show "five_high_physical_face ((five_point_two_word ^^ n) w) j =
      five_high_physical_face ((five_point_two_word ^^ (n+6)) w) j"
    using first second periodic by simp
  obtain us where us: "(five_point_two_word ^^ n) w = five_wake_issued (n mod 6) (k+n div 6) h @ us"
    using earlier_bound by (auto simp: append_assoc)
  obtain vs where vs: "(five_point_two_word ^^ (n+6)) w =
      five_wake_issued (n mod 6) (k+(n+6) div 6) h @ vs"
    using after by (auto simp: append_assoc)
  have phase: "n mod 6 < 6" by simp
  note ports = five_wake_same_phase_low_port[OF phase us vs]
  show "reflected_padded_source ((five_point_two_word ^^ n) w) 0 =
      reflected_padded_source ((five_point_two_word ^^ (n+6)) w) 0" by (rule conjunct1[OF ports])
  show "reflected_padded_source ((five_point_two_word ^^ n) w) 1 =
      reflected_padded_source ((five_point_two_word ^^ (n+6)) w) 1" by (rule conjunct2[OF ports])
  show "\<exists>tail. (five_point_two_word ^^ (n+6)) w =
      five_wake_issued ((n+6) mod 6) (k+(n+6) div 6) h @
        concat (replicate (m-(n+6)) five_wake_clear_supplier) @ tail"
    using after by simp
qed

text \<open>Equality of the actual ordered low ports and the two actual
high inlet digits determines both physical width events.\<close>

lemma five_point_ordered_width_channels:
  fixes u v :: "nat list"
  assumes udec: "reflected_decimal u" and vdec: "reflected_decimal v"
    and ucanon: "reflected_trim_high u = u" and vcanon: "reflected_trim_high v = v"
    and uborder: "five_point_border (reflected_padded_source u 0) (reflected_padded_source u 1)"
    and vborder: "five_point_border (reflected_padded_source v 0) (reflected_padded_source v 1)"
    and low0: "reflected_padded_source u 0 = reflected_padded_source v 0"
    and low1: "reflected_padded_source u 1 = reflected_padded_source v 1"
    and high0: "five_high_physical_face u 0 = five_high_physical_face v 0"
    and high1: "five_high_physical_face u 1 = five_high_physical_face v 1"
  shows "five_wake_tick_channels u = five_wake_tick_channels v"
proof -
  let ?um = "reflected_physical_word 5 u"
  let ?vm = "reflected_physical_word 5 v"
  have first: "int (length ?um) - int (length u) = int (length ?vm) - int (length v)"
    using fringe_step_width[OF udec uborder] fringe_step_width[OF vdec vborder]
    by (simp only: low0 low1; linarith)
  have uimage: "five_point_image (decimal_lsd_value u)" by (rule five_wake_border_image[OF udec uborder])
  have vimage: "five_point_image (decimal_lsd_value v)" by (rule five_wake_border_image[OF vdec vborder])
  have umdec: "reflected_decimal ?um" by (rule five_point_physical_decimal[OF udec])
  have vmdec: "reflected_decimal ?vm" by (rule five_point_physical_decimal[OF vdec])
  have umimage: "five_point_image (decimal_lsd_value ?um)" by (rule fringe_image_step[OF udec ucanon uimage])
  have vmimage: "five_point_image (decimal_lsd_value ?vm)" by (rule fringe_image_step[OF vdec vcanon vimage])
  have umborder: "five_point_border (reflected_padded_source ?um 0) (reflected_padded_source ?um 1)"
    by (rule fringe_image_border[OF umdec umimage])
  have vmborder: "five_point_border (reflected_padded_source ?vm 0) (reflected_padded_source ?vm 1)"
    by (rule fringe_image_border[OF vmdec vmimage])
  have utrim: "five_point_trim (reflected_padded_source ?um 0) (reflected_padded_source ?um 1) =
      five_high_face_trim (five_high_physical_face u)"
    using five_physical_high_face_action(2)[OF udec ucanon uborder]
    by (simp only: five_high_face_trim_def five_high_physical_face_def)
  have vtrim: "five_point_trim (reflected_padded_source ?vm 0) (reflected_padded_source ?vm 1) =
      five_high_face_trim (five_high_physical_face v)"
    using five_physical_high_face_action(2)[OF vdec vcanon vborder]
    by (simp only: five_high_face_trim_def five_high_physical_face_def)
  have trim: "five_high_face_trim (five_high_physical_face u) =
      five_high_face_trim (five_high_physical_face v)"
    by (simp only: five_high_face_trim_def high0 high1)
  have second: "int (length (five_point_two_word u)) - int (length ?um) =
      int (length (five_point_two_word v)) - int (length ?vm)"
    using fringe_step_width[OF umdec umborder] fringe_step_width[OF vmdec vmborder]
      utrim vtrim trim by (simp only: five_point_two_word_def; linarith)
  have first_neg: "int (length u) - int (length ?um) = int (length v) - int (length ?vm)"
    using first by linarith
  have second_neg: "int (length ?um) - int (length (five_point_two_word u)) =
      int (length ?vm) - int (length (five_point_two_word v))" using second by linarith
  show ?thesis by (simp only: five_wake_tick_channels_def first first_neg second second_neg)
qed

corollary five_wake_supplied_cyclic_width_channels:
  fixes w suffix :: "nat list" and k h m n d :: nat and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and clear: "1 \<le> h"
    and source: "w = five_wake_issued 0 k h @ concat (replicate m five_wake_clear_supplier) @ suffix"
    and funded: "n+6 \<le> m" and size: "4 \<le> d"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (d+2*(n+6)) \<Longrightarrow>
      five_high_physical_face w x = G x"
    and returns: "(five_wake_grammar_step ^^ 6) G = G"
  shows "five_wake_tick_channels ((five_point_two_word ^^ n) w) =
    five_wake_tick_channels ((five_point_two_word ^^ (n+6)) w)"
proof -
  let ?u = "(five_point_two_word ^^ n) w"
  let ?v = "(five_point_two_word ^^ (n+6)) w"
  have bound: "(0::nat) < 6" by simp
  have earlier_bound: "n \<le> m" using funded by arith
  note left = five_wake_supplied_physical_horizon[OF bound dec clear source earlier_bound]
  note right = five_wake_supplied_physical_horizon[OF bound dec clear source funded]
  obtain us where us: "?u = five_wake_issued (n mod 6) (k+n div 6) h @ us"
    using left by (auto simp: append_assoc)
  obtain vs where vs: "?v = five_wake_issued (n mod 6) (k+(n+6) div 6) h @ vs"
    using right by (auto simp: append_assoc)
  have phase: "n mod 6 < 6" by simp
  have uborder: "five_point_border (reflected_padded_source ?u 0) (reflected_padded_source ?u 1)"
    using five_wake_issued_border_trim[OF phase us] by blast
  have vborder: "five_point_border (reflected_padded_source ?v 0) (reflected_padded_source ?v 1)"
    using five_wake_issued_border_trim[OF phase vs] by blast
  note ports = five_wake_same_phase_low_port[OF phase us vs]
  have udec: "reflected_decimal ?u" by (rule five_wake_iterated_pair_decimal[OF dec])
  have vdec: "reflected_decimal ?v" by (rule five_wake_iterated_pair_decimal[OF dec])
  have canon: "reflected_trim_high ((five_point_two_word ^^ t) w) = (five_point_two_word ^^ t) w" for t
    by (cases t) (simp_all add: canonical five_point_two_canonical funpow.simps)
  have dcast: "(4::int) \<le> int d" using size by simp
  have zero: "(0::int) < int d" using dcast by linarith
  have one: "(1::int) < int d" using dcast by linarith
  note high0 = five_wake_supplied_cyclic_ordered_faces(1)
    [where w=w and suffix=suffix and k=k and h=h and m=m and n=n and d=d and G=G and j=0,
      OF dec canonical clear source funded size exterior initial returns _ zero]
  note high1 = five_wake_supplied_cyclic_ordered_faces(1)
    [where w=w and suffix=suffix and k=k and h=h and m=m and n=n and d=d and G=G and j=1,
      OF dec canonical clear source funded size exterior initial returns _ one]
  have h0: "five_high_physical_face ?u 0 = five_high_physical_face ?v 0" by (rule high0; simp)
  have h1: "five_high_physical_face ?u 1 = five_high_physical_face ?v 1" by (rule high1; simp)
  show ?thesis by (rule five_point_ordered_width_channels
    [OF udec vdec canon canon uborder vborder conjunct1[OF ports] conjunct2[OF ports] h0 h1])
qed

ML \<open>
  val checked = @{thms five_wake_retained_scan_conservation five_wake_retained_scan_bound
    five_wake_unissued_suffix_required five_wake_retained_physical_step
    five_wake_supplier_variable_physical_faces
    five_wake_supplier_variable_count five_wake_scanned_physical_prefix five_wake_supplier_scanned_extension
    five_wake_supplier_suffix_guard five_wake_supplier_reissue_visible
    five_wake_supplier_guarded_reissues five_wake_supplier_tail five_wake_supplier_reissue_202
    five_wake_supplier_suffix_5_obstruction
    five_wake_supplier_scan
    five_wake_supplied_physical_step five_wake_supplied_physical_horizon
    five_wake_image_grammar_tight_cone
    five_wake_supplied_cyclic_ordered_faces five_point_ordered_width_channels
    five_wake_supplied_cyclic_width_channels};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted wake grammar compiler";
\<close>

end
