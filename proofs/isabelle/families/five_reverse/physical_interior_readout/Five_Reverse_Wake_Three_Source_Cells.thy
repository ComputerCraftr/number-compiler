theory Five_Reverse_Wake_Three_Source_Cells
  imports Five_Reverse_Wake_Mover_High_Source
begin

text \<open>These are the three actual source cells after the finite mover
supply. The two ordered seam checks and the nonzero output sentinel preserve
one supplier at the next physical pair. No executable-language refinement,
second reissue, or high-face return is asserted.\<close>

theorem five_wake_three_source_cells_physical:
  fixes w suffix :: "nat list" and p k h m a b c j cap :: nat and x :: int
  assumes phase: "p < 6" and dec: "reflected_decimal w"
    and canonical: "reflected_trim_high w = w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ [a,b,c] @ suffix"
    and first: "five_point_stencil 7 0 a = 7"
    and second: "five_point_stencil 0 a b = 0"
    and sentinel: "five_point_stencil a b c \<noteq> 0"
    and positive: "0 < j" and cut: "2 \<le> j + five_wake_trim p"
    and width_guard: "int (length w) + 2 \<le> int cap + int (five_wake_trim p) +
        int (five_point_trim (reflected_padded_source (reflected_physical_word 5 w) 0)
          (reflected_padded_source (reflected_physical_word 5 w) 1))"
  shows "\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
        concat (replicate (Suc m) five_wake_clear_supplier) @ [five_point_stencil a b c] @ tail \<and>
      int (length tail) + int (five_point_trim
        (reflected_padded_source (reflected_physical_word 5 w) 0)
        (reflected_padded_source (reflected_physical_word 5 w) 1)) = int (length suffix) + 2"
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
    "length (five_point_two_word w) \<le> cap"
proof -
  let ?z = "five_point_stencil a b c"
  have response: "five_wake_scan 7 0 [a,b,c] =
      ([7,0] @ concat (replicate 0 five_wake_clear_supplier) @ [?z],(b,c))"
    by (simp add: Let_def first second)
  have visible: "[?z] \<noteq> []" "last [?z] \<noteq> 0" using sentinel by simp_all
  note physical = five_wake_supplier_variable_physical_faces
    [where w=w and suffix=suffix and extra="[a,b,c]" and more="[?z]" and p=p and k=k
      and h=h and m=m and r=0 and a=b and b=c and j=j,
      OF phase dec canonical clear source response visible positive cut]
  note retained = five_wake_supplier_physical_tail_length
    [where w=w and suffix=suffix and extra="[a,b,c]" and more="[?z]" and p=p and k=k
      and h=h and m=m and r=0 and a=b and b=c,
      OF phase dec canonical clear source response visible]
  show "\<exists>tail. five_point_two_word w =
      five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
        concat (replicate (Suc m) five_wake_clear_supplier) @ [?z] @ tail \<and>
      int (length tail) + int (five_point_trim
        (reflected_padded_source (reflected_physical_word 5 w) 0)
        (reflected_padded_source (reflected_physical_word 5 w) 1)) = int (length suffix) + 2"
    using retained by simp
  show "reflected_padded_source (five_point_two_word w) j =
      5 * (five_stage_digit (reflected_padded_source w (j+five_wake_trim p-1))
        (reflected_padded_source w (j+five_wake_trim p)) mod 2) +
      five_stage_digit (reflected_padded_source w (j+five_wake_trim p-2))
        (reflected_padded_source w (j+five_wake_trim p-1)) div 2"
    by (rule physical(2))
  show "fringe_cell (reflected_physical_word 5 w) x =
      5*(fringe_cell w (int (length w)-1-x) mod 2) +
        fringe_cell w (int (length w)-x) div 2"
    by (rule physical(3)[where x=x])
  show "five_high_physical_face (five_point_two_word w) =
      five_high_face_step (five_high_physical_face w)" by (rule physical(4))
  show "length (five_point_two_word w) \<le> cap" using physical(5)[where cap=cap] width_guard by blast
qed

ML \<open>
  val checked = @{thms five_wake_three_source_cells_physical};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted three-cell mover source";
\<close>
end
