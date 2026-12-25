import sys


def age_of(id):
    return 30 if id == 1 else None


print(age_of(len(sys.argv) + 1) + 1)
