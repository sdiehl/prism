! gfortran -O3 -ffp-contract=off heat.f90 -o heat
program heat
  use iso_fortran_env, only: real64
  implicit none
  integer, parameter :: n = 256
  real(real64), target :: first(n,n), second(n,n)
  real(real64), pointer, contiguous :: a(:,:), b(:,:), tmp(:,:)
  real(real64) :: change
  a => first
  b => second
  a = 0
  a(:,1) = 1
  b = a
  do
    b(2:n-1,2:n-1) = 0.25_real64 * (a(2:n-1,1:n-2) + a(2:n-1,3:n) &
                                  + a(1:n-2,2:n-1) + a(3:n,2:n-1))
    change = maxval(abs(b - a))
    tmp => a
    a => b
    b => tmp
    if (change <= 0.001_real64) exit
  end do
  print *, sum(a)
end program
