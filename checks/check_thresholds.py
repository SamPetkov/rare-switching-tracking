"""Reproduce the rounded tolerance thresholds in the preprint."""

from math import exp, log


def root(f, left, right):
    """Bisect a continuous sign-changing function, orienting either way."""
    sign = 1 if f(left) < 0 else -1
    if not sign*f(left) < 0 < sign*f(right):
        raise ValueError("Invalid bracket")
    for _ in range(60):
        x = (left + right) / 2
        if sign*f(x) <= 0:
            left = x
        else:
            right = x
    if abs(f(x)) > 1e-13:
        raise ArithmeticError("Root residual")
    return x


def threshold(eta):
    p, q = 1 - eta, eta
    a = log(p/q)
    d = (p - q)*a
    zeta = root(lambda z: z + exp(z - a) - 1, 0, a)
    kappa = d*(1 - zeta)/(q*zeta*zeta)
    eps_star = kappa*zeta/(a + zeta) - 1
    return eps_star, kappa


def counter_coefficient(eta, epsilon):
    p, q = 1 - eta, eta
    a = log(p/q)
    d = (p - q)*a
    b = root(lambda x: x*(p*p/q*exp(-x) - q) - d/(1 + epsilon), a, 2*a)
    return 2/b


def main():
    for eta, expected in [(0.1, 0.86), (0.2, 0.67), (0.3, 0.53), (0.4, 0.43)]:
        eps_star, _ = threshold(eta)
        if round(eps_star, 2) != expected:
            raise ArithmeticError("Threshold rounding")
        print(f"eta={eta} epsilon_star={eps_star:.8f}")

    eta = 0.3
    eps_star, kappa = threshold(eta)
    a = log((1 - eta)/eta)
    for epsilon, expected in [(0.25, 1.83), (1.0, 1.49)]:
        coefficient = counter_coefficient(eta, epsilon)
        if round(coefficient, 2) != expected:
            raise ArithmeticError("Counter coefficient rounding")
        print(f"eta={eta} epsilon={epsilon} counter coefficient={coefficient:.8f}")
        if epsilon < eps_star:
            lower = 2*(kappa - 1 - epsilon)/(a*kappa)
            if not (round(lower, 2) == 1.77 and lower < coefficient):
                raise ArithmeticError("Lower bound comparison")
            print(f"  general lower bound={lower:.8f}")


if __name__ == "__main__":
    main()
