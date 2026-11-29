#include <absi/polar.h>

#include <algorithm>
#include <stdexcept>
#include <numbers>
#include <cmath>

using namespace polar;

static Real argument(const ampl::Amplitude &z);

PositiveInterval::PositiveInterval(const Real a, const Real b) : min(a), max(b)
{
    if (a < 0 || b < 0)
    {
        throw std::range_error("Negative init. for positive interval");
    }
    if (a > b)
    {
        std::swap(min, max);
    }
}

PositiveInterval::PositiveInterval(const Real a) : PositiveInterval(a, a) {}

PositiveInterval PositiveInterval::operator+(const PositiveInterval &other) const
{
    return PositiveInterval(min + other.min, max + other.max);
}

PositiveInterval PositiveInterval::operator*(const PositiveInterval &other) const
{
    return PositiveInterval(min * other.min, max * other.max);
}

PositiveInterval polar::PositiveInterval::operator|(const PositiveInterval &other) const
{
    return PositiveInterval(std::min(min, other.min), std::max(max, other.max));
}

bool polar::PositiveInterval::operator==(const PositiveInterval &other) const
{
    return (min == other.min) && (max == other.max);
}

static constexpr Real TWO = 2.0;
// Angles are measured in half-turns.
static Real mod2(Real x) noexcept
{
    x = std::fmod(x, TWO);
    if (x < 0)
        x += TWO;
    return x == TWO ? 0.0 : x;
}

AngleInterval::AngleInterval(Real start, Real width)
    : _min(width >= TWO ? 0.0 : mod2(start)),
      _delta(std::clamp(width, 0.0, TWO)) {}

AngleInterval::AngleInterval(Real a) : AngleInterval(a, 0.0) {}

AngleInterval AngleInterval::min_max(Real a, Real b) noexcept
{
    return AngleInterval(a, b >= a ? b - a : mod2(b - a));
}

AngleInterval AngleInterval::operator+(const AngleInterval &other) const noexcept
{
    return AngleInterval(_min + other._min, _delta + other._delta);
}

AngleInterval AngleInterval::operator|(const AngleInterval &other) const noexcept
{
    if (_delta == TWO || other._delta == TWO)
        return AngleInterval(0.0, TWO);

    // Lift each arc into a window beginning at the other arc's start.
    const Real from_here = std::max(_delta, mod2(other._min - _min) + other._delta);
    const Real from_other = std::max(other._delta, mod2(_min - other._min) + _delta);
    return from_here <= from_other ? AngleInterval(_min, from_here)
                                   : AngleInterval(other._min, from_other);
}

bool AngleInterval::operator==(const AngleInterval &other) const noexcept
{
    return _min == other._min && _delta == other._delta;
}

Real AngleInterval::min() const noexcept { return _min; }
Real AngleInterval::delta() const noexcept { return _delta; }
Real AngleInterval::max() const noexcept
{
    auto m = _min + _delta;
    if (m > TWO)
        m -= TWO;
    return m;
}

Interval::Interval(PositiveInterval mod, AngleInterval arg)
    : mod(mod), arg(mod.max == 0.0 ? AngleInterval(0.0) : arg) {}

polar::Interval::Interval() : mod(PositiveInterval(0.)), arg(AngleInterval(0.)) {};

polar::Interval::Interval(const polar::Real value) : mod(PositiveInterval(std::abs(value))),
                                                     arg(AngleInterval(value < 0. ? 1. : 0.)) {}

polar::Interval::Interval(const ampl::Amplitude z) : mod(PositiveInterval(std::abs(z))), arg(argument(z)) {}

static Real argument(const ampl::Amplitude &z)
{
    if (z.imag() == 0)
    {
        return z.real() >= 0 ? 0. : 1.;
    }
    if (z.real() == 0)
    {
        return z.imag() >= 0 ? .5 : 1.5;
    }
    return std::arg(z) / std::numbers::pi;
}

Interval polar::Interval::exp_2ipi_over(int n)
{
    return Interval(PositiveInterval(1.), AngleInterval(2. / n));
}

Interval polar::Interval::operator+(const Interval &other) const
{
    if (is_real() && other.is_real())
        return Interval(to_real() + other.to_real());
    return enclosing_sum(other);
}

Interval Interval::enclosing_sum(const Interval &other) const
{
    if (mod.max == 0.0)
        return other;
    if (other.mod.max == 0.0)
        return *this;
    return Interval(PositiveInterval(0.0, mod.max + other.mod.max), AngleInterval(0.0, TWO));
}

Interval Interval::operator*(const Interval &other) const noexcept
{
    if (*this == zero || other == zero)
    {
        return zero;
    }
    return Interval(mod * other.mod, arg + other.arg);
}

Interval polar::Interval::operator|(const Interval &other) const noexcept
{
    if (mod.max == 0.0)
        return Interval(mod | other.mod, other.arg);
    if (other.mod.max == 0.0)
        return Interval(mod | other.mod, arg);
    return Interval(mod | other.mod, arg | other.arg);
}

bool polar::Interval::operator==(const Interval &other) const noexcept
{
    return (mod == other.mod) && (arg == other.arg);
}

std::string polar::Interval::to_string(bool strict) const noexcept
{
    if (!strict)
    {
        if (is_real())
            return std::to_string(to_real());
    }
    return "{mod: " + std::to_string(mod.min) + " " + std::to_string(mod.max) + " arg: " + std::to_string(arg._min) + " " + std::to_string(arg._delta) + "}";
}

polar::Real polar::Interval::norm()
{
    return arg._delta * mod.max / 2; // TODO: better approximation
}

bool polar::Interval::is_real() const noexcept
{
    return mod.min == mod.max && (arg._delta == 0) && (arg._min == 0. || arg._min == 1.);
}

polar::Real polar::Interval::to_real() const
{
    if (!is_real())
    {
        throw std::logic_error("Not a real number");
    }
    return mod.min * ((arg._min == 0.) ? 1. : -1.);
}
